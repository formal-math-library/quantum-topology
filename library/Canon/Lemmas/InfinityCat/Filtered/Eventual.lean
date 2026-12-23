import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.Filtered.Cells

/-!
# Lifting problems solved after transport along a filtered base

For a map `q : X ⟶ B ⊗ K` a lifting problem consists of a map `i : M ⟶ N`, a map `v : N ⟶ B`,
a vertex `k` of `K` and a map `u : M ⟶ X` over `(v, k)`. It is solvable if, after transporting
`u` along finitely many edges of `K`, it has a solution over the vertex reached. When `K` is the
shape of a diagram of spaces and the fibres over a vertex of `B` are its values, this says that
relative homotopy classes become trivial in the colimit.

Solvable problems are closed under restriction, composition and, for a left fibration, cobase
change; hence it suffices to solve the problems on cells.

## Main results

* `SSet.Eventual.Solvable`: the predicate.
* `SSet.Eventual.Solvable.of_homotopy`: invariance under homotopies over a fixed vertex.
* `SSet.Eventual.Solvable.of_isPushout`: closure under cobase change.
* `SSet.Eventual.solvable_of_cells`: problems on finite pairs from problems on cells.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

/-- The map from `Δ[1]` classifying an edge. -/
noncomputable def Edge.toMap {K : SSet.{u}} {k k' : K _⦋0⦌} (e : Edge k k') : Δ[1] ⟶ K :=
  yonedaEquiv.symm e.edge

/-- The map of an edge at the end `0` of a cylinder is the source. -/
@[reassoc]
lemma Edge.ι₀_snd_toMap {K : SSet.{u}} {k k' : K _⦋0⦌} (e : Edge k k') (M : SSet.{u}) :
    (ι₀ : M ⟶ M ⊗ Δ[1]) ≫ snd _ _ ≫ e.toMap = const k := by
  rw [ι₀_snd_assoc, const_comp]
  refine congrArg const ?_
  rw [Edge.toMap, ← yonedaEquiv.apply_symm_apply (stdSimplex.obj₀Equiv.symm (0 : Fin 2)),
    ← yonedaEquiv_comp]
  exact (congrArg yonedaEquiv (congrArg (· ≫ _) (by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.δ_one_eq_const, yonedaEquiv_const] :
    yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = stdSimplex.δ 1))).trans
      ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
        ((congrArg _ (Equiv.apply_symm_apply _ _)).trans e.src_eq))

/-- The map of an edge at the end `1` of a cylinder is the target. -/
@[reassoc]
lemma Edge.ι₁_snd_toMap {K : SSet.{u}} {k k' : K _⦋0⦌} (e : Edge k k') (M : SSet.{u}) :
    (ι₁ : M ⟶ M ⊗ Δ[1]) ≫ snd _ _ ≫ e.toMap = const k' := by
  rw [ι₁_snd_assoc, const_comp]
  refine congrArg const ?_
  rw [Edge.toMap, ← yonedaEquiv.apply_symm_apply (stdSimplex.obj₀Equiv.symm (1 : Fin 2)),
    ← yonedaEquiv_comp]
  exact (congrArg yonedaEquiv (congrArg (· ≫ _) (by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, stdSimplex.δ_zero_eq_const, yonedaEquiv_const] :
    yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = stdSimplex.δ 0))).trans
      ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
        ((congrArg _ (Equiv.apply_symm_apply _ _)).trans e.tgt_eq))

namespace Eventual

/-! ### Maps out of two copies of a simplicial set -/

section Ends

variable {M Z X : SSet.{u}}

/-- The simplices of `∂Δ[1]` are constant. -/
lemma boundary_one_const {n : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj n)
    (i : Fin (n.unop.len + 1)) :
    stdSimplex.asOrderHom s.1 i = stdSimplex.asOrderHom s.1 0 := by
  by_contra hi
  apply s.2
  intro j
  by_contra hj
  simp only [not_exists] at hj
  have := hj i
  have := hj 0
  omega

/-- The end `ε` of the boundary of `Δ[1]`. -/
noncomputable def endVertex (ε : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm ε, by
    intro h
    obtain ⟨a, ha⟩ := h (1 - ε)
    revert ha
    fin_cases ε <;> fin_cases a <;> intro ha <;> exact absurd (congrArg Fin.val ha) (by decide)⟩

/-- The map given by `f` at the end `0` and by `g` at the end `1`. -/
noncomputable def endsDesc (f g : M ⊗ Z ⟶ X) : (M ⊗ (∂Δ[1] : SSet.{u})) ⊗ Z ⟶ X where
  app n := ↾fun z ↦
    if stdSimplex.asOrderHom z.1.2.1 0 = 0 then f.app n ((z.1.1, z.2) : (M ⊗ Z).obj n)
    else g.app n ((z.1.1, z.2) : (M ⊗ Z).obj n)
  naturality n m a := by
    ext ⟨⟨x, s⟩, z⟩
    change ite (stdSimplex.asOrderHom s.1 (a.unop.toOrderHom 0) = 0) _ _ =
      X.map a (ite (stdSimplex.asOrderHom s.1 0 = 0) _ _)
    rw [boundary_one_const s]
    split
    · exact NatTrans.naturality_apply f a ((x, z) : (M ⊗ Z).obj n)
    · exact NatTrans.naturality_apply g a ((x, z) : (M ⊗ Z).obj n)

/-- The end `ε` of two copies of `M`. -/
noncomputable def endIncl (M : SSet.{u}) (ε : Fin 2) : M ⟶ M ⊗ (∂Δ[1] : SSet.{u}) :=
  lift (𝟙 M) (const (endVertex ε))

/-- `endsDesc` at the end `0`. -/
@[reassoc (attr := simp)]
lemma endIncl_zero_endsDesc (f g : M ⊗ Z ⟶ X) : endIncl M 0 ▷ Z ≫ endsDesc f g = f := by
  refine hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact (if_pos rfl : (if (0 : Fin 2) = 0 then f.app n z else g.app n z) = _)

/-- `endsDesc` at the end `1`. -/
@[reassoc (attr := simp)]
lemma endIncl_one_endsDesc (f g : M ⊗ Z ⟶ X) : endIncl M 1 ▷ Z ≫ endsDesc f g = g := by
  refine hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact (if_neg (by decide) : (if (1 : Fin 2) = 0 then f.app n z else g.app n z) = _)

/-- Maps out of two copies are determined by their restrictions. -/
lemma ends_hom_ext {f g : (M ⊗ (∂Δ[1] : SSet.{u})) ⊗ Z ⟶ X}
    (h : ∀ ε, endIncl M ε ▷ Z ≫ f = endIncl M ε ▷ Z ≫ g) : f = g := by
  refine hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x, s⟩, z⟩ ↦ ?_
  have hs : s = ((const (endVertex (stdSimplex.asOrderHom s.1 0)) : M ⟶ _).app n x) := by
    apply Subtype.ext
    refine stdSimplex.objEquiv.injective ?_
    ext i
    exact congrArg Fin.val (boundary_one_const s i)
  rw [hs]
  exact congrArg (fun φ : M ⊗ Z ⟶ X ↦ φ.app n (x, z)) (h _)

/-- Maps out of two copies, not multiplied, are determined by their restrictions. -/
lemma ends_hom_ext' {f g : M ⊗ (∂Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ ε, endIncl M ε ≫ f = endIncl M ε ≫ g) : f = g := by
  refine hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ ↦ ?_
  have hs : s = ((const (endVertex (stdSimplex.asOrderHom s.1 0)) : M ⟶ _).app n x) := by
    apply Subtype.ext
    refine stdSimplex.objEquiv.injective ?_
    ext i
    exact congrArg Fin.val (boundary_one_const s i)
  rw [hs]
  exact congrArg (fun φ : M ⟶ X ↦ φ.app n x) (h _)

/-- Two copies of `M` in the cylinder, at its ends. -/
lemma endIncl_whiskerLeft (M : SSet.{u}) :
    endIncl M 0 ≫ M ◁ ∂Δ[1].ι = ι₀ ∧ endIncl M 1 ≫ M ◁ ∂Δ[1].ι = ι₁ :=
  ⟨rfl, rfl⟩

end Ends

variable {K B X : SSet.{u}} (q : X ⟶ B ⊗ K)

/-- The lifting problem `u` for `i : M ⟶ N`, over `v : N ⟶ B` and the vertex `k` of `K`, has a
solution after transport along finitely many edges of `K`. -/
inductive Solvable {M N : SSet.{u}} (i : M ⟶ N) (v : N ⟶ B) : K _⦋0⦌ → (M ⟶ X) → Prop
  | base {k : K _⦋0⦌} (w : N ⟶ X) : w ≫ q = lift v (const k) → Solvable i v k (i ≫ w)
  | step {k k' : K _⦋0⦌} {u : M ⟶ X} (e : Edge k k') (H : M ⊗ Δ[1] ⟶ X) :
      H ≫ q = lift (fst _ _ ≫ i ≫ v) (snd _ _ ≫ e.toMap) → ι₀ ≫ H = u →
      Solvable i v k' (ι₁ ≫ H) → Solvable i v k u

variable {q} {M N : SSet.{u}} {i : M ⟶ N} {v : N ⟶ B} {k : K _⦋0⦌}

/-- A solvable problem lies over its map to `B` and its vertex of `K`. -/
lemma Solvable.over {u : M ⟶ X} (h : Solvable q i v k u) :
    u ≫ q = lift (i ≫ v) (const k) := by
  induction h with
  | base w hw => rw [Category.assoc, hw, comp_lift, comp_const]
  | step e H hH h₀ _ _ =>
    rw [← h₀, Category.assoc, hH, comp_lift, ι₀_fst_assoc, Edge.ι₀_snd_toMap]

/-- Transport along an edge of `K`, for a left fibration. -/
theorem exists_transport (hq : leftFibrations q) {A : SSet.{u}} (u : A ⟶ X) {w : A ⟶ B}
    {k k' : K _⦋0⦌} (hu : u ≫ q = lift w (const k)) (e : Edge k k') :
    ∃ H : A ⊗ Δ[1] ⟶ X, H ≫ q = lift (fst _ _ ≫ w) (snd _ _ ≫ e.toMap) ∧ ι₀ ≫ H = u := by
  let j := (⊥ : A.Subcomplex).ι
  let r : ((⊥ : A.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X := (⊥ : A.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ u
  obtain ⟨H, hH, -, h₀⟩ := hq.exists_homotopy_lift j (lift (fst A _ ≫ w) (snd _ _ ≫ e.toMap)) r u
    (by ext n ⟨⟨_, hx⟩, _⟩ <;> exact hx.elim)
    (by rw [hu, comp_lift, ι₀_fst_assoc, Edge.ι₀_snd_toMap])
    (by ext n ⟨_, hx⟩; exact hx.elim)
  exact ⟨H, hH, h₀⟩

/-- Transport of a homotopy with one end given. -/
theorem exists_transport_homotopy (hq : leftFibrations q) {u : M ⟶ X} {w : M ⟶ B}
    {k k' : K _⦋0⦌} (e : Edge k k') (H : M ⊗ Δ[1] ⟶ X)
    (hH : H ≫ q = lift (fst _ _ ≫ w) (snd _ _ ≫ e.toMap)) (h₀ : ι₀ ≫ H = u)
    (G : M ⊗ Δ[1] ⟶ X) (hG : G ≫ q = lift (fst _ _ ≫ w) (const k)) (hG₀ : ι₀ ≫ G = u) :
    ∃ (H' G' : M ⊗ Δ[1] ⟶ X),
      H' ≫ q = lift (fst _ _ ≫ w) (snd _ _ ≫ e.toMap) ∧ ι₀ ≫ H' = ι₁ ≫ G ∧
      G' ≫ q = lift (fst _ _ ≫ w) (const k') ∧ ι₀ ≫ G' = ι₁ ≫ H ∧ ι₁ ≫ G' = ι₁ ≫ H' := by
  have : Mono (ι₀ : M ⟶ M ⊗ Δ[1]) := mono_of_mono_fac (ι₀_fst M)
  obtain ⟨L, hL, hL', hL₀⟩ := hq.exists_homotopy_lift (ι₀ : M ⟶ M ⊗ Δ[1])
    (lift (fst _ _ ≫ fst _ _ ≫ w) (snd _ _ ≫ e.toMap)) H G
    (by rw [hH, comp_lift, whiskerRight_fst_assoc, ι₀_fst_assoc, whiskerRight_snd_assoc])
    (by rw [hG, comp_lift, ι₀_fst_assoc, Edge.ι₀_snd_toMap])
    (by rw [hG₀, h₀])
  refine ⟨ι₁ ▷ _ ≫ L, ι₁ ≫ L, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hL, comp_lift, whiskerRight_fst_assoc, ι₁_fst_assoc,
      whiskerRight_snd_assoc]
  · rw [← Category.assoc, ι₀_comp, Category.assoc, hL₀]
  · rw [Category.assoc, hL, comp_lift, ι₁_fst_assoc, Edge.ι₁_snd_toMap]
  · rw [← hL', ← Category.assoc, ← Category.assoc, ι₁_comp]
  · rw [← Category.assoc, ← Category.assoc, ι₁_comp]

/-- Solvability passes along a homotopy over a fixed vertex. -/
theorem Solvable.of_homotopy (hq : leftFibrations q) [Mono i] {x : M ⟶ X}
    (hx : Solvable q i v k x) : ∀ {G : M ⊗ Δ[1] ⟶ X},
      G ≫ q = lift (fst _ _ ≫ i ≫ v) (const k) → ι₀ ≫ G = x → Solvable q i v k (ι₁ ≫ G) := by
  induction hx with
  | base w hw =>
    intro G hG hG₀
    obtain ⟨L, hL, hL', hL₀⟩ := hq.exists_homotopy_lift i
      (lift (fst _ _ ≫ v) (const _)) G w
      (by rw [hG, comp_lift, whiskerRight_fst_assoc, comp_const])
      (by rw [hw, comp_lift, ι₀_fst_assoc, comp_const]) hG₀.symm
    rw [← hL', ← Category.assoc, ι₁_comp, Category.assoc]
    refine .base _ ?_
    rw [Category.assoc, hL, comp_lift, ι₁_fst_assoc, comp_const]
  | step e H hH h₀ _ ih =>
    intro G hG hG₀
    obtain ⟨H', G', hH', hH'₀, hG', hG'₀, hG'₁⟩ :=
      exists_transport_homotopy hq e H hH h₀ G hG hG₀
    exact .step e H' hH' hH'₀ (hG'₁ ▸ ih hG' hG'₀)

/-- Solvability passes to a restriction along a map of pairs. -/
theorem Solvable.precomp {M' N' : SSet.{u}} {i' : M' ⟶ N'} (a : M' ⟶ M) (b : N' ⟶ N)
    (w : a ≫ i = i' ≫ b) {u : M ⟶ X} (h : Solvable q i v k u) :
    Solvable q i' (b ≫ v) k (a ≫ u) := by
  induction h with
  | base z hz =>
    rw [← Category.assoc, w, Category.assoc]
    exact .base _ (by rw [Category.assoc, hz, comp_lift, comp_const])
  | step e H hH h₀ _ ih =>
    refine .step e (a ▷ _ ≫ H) ?_ (by rw [← h₀, ← Category.assoc, ι₀_comp, Category.assoc]) ?_
    · rw [Category.assoc, hH, comp_lift, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
        ← Category.assoc a i v, w, Category.assoc]
    · rw [← Category.assoc, ι₁_comp, Category.assoc]
      exact ih

/-- Solvability along a composite. -/
theorem Solvable.comp {P : SSet.{u}} {j : N ⟶ P} {w : P ⟶ B} {u : M ⟶ X}
    (hv : j ≫ w = v) (h : Solvable q i v k u)
    (h' : ∀ (k' : K _⦋0⦌) (z : N ⟶ X), z ≫ q = lift v (const k') → Solvable q j w k' z) :
    Solvable q (i ≫ j) w k u := by
  induction h with
  | base z hz =>
    have hj := h' _ z hz
    have := hj.precomp (i' := i ≫ j) i (𝟙 P) (Category.comp_id _).symm
    rwa [Category.id_comp] at this
  | step e H hH h₀ _ ih => exact .step e H (by rw [hH, Category.assoc, hv]) h₀ ih

/-- Solvability passes along a cobase change, for a left fibration. -/
theorem Solvable.of_isPushout (hq : leftFibrations q) [Mono i] {M₂ N₂ : SSet.{u}}
    {i₂ : M₂ ⟶ N₂} {a : M ⟶ M₂} {b : N ⟶ N₂} (sq : IsPushout a i i₂ b) {v₂ : N₂ ⟶ B}
    (hv : b ≫ v₂ = v) {u : M₂ ⟶ X} (hu : u ≫ q = lift (i₂ ≫ v₂) (const k))
    (h : Solvable q i v k (a ≫ u)) : Solvable q i₂ v₂ k u := by
  suffices ∀ {k : K _⦋0⦌} {x : M ⟶ X}, Solvable q i v k x → ∀ (u : M₂ ⟶ X),
      u ≫ q = lift (i₂ ≫ v₂) (const k) → ∀ G : M ⊗ Δ[1] ⟶ X,
        G ≫ q = lift (fst _ _ ≫ i ≫ v) (const k) → ι₀ ≫ G = x → ι₁ ≫ G = a ≫ u →
          Solvable q i₂ v₂ k u by
    refine this h u hu (fst _ _ ≫ a ≫ u) ?_ (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc])
    rw [Category.assoc, Category.assoc, hu, comp_lift, comp_lift, comp_const, comp_const,
      ← Category.assoc a, sq.w, Category.assoc, hv]
  intro k x hx
  induction hx with
  | base w hw =>
    intro u hu G hG hG₀ hG₁
    obtain ⟨L, hL, hL', -⟩ := hq.exists_homotopy_lift i
      (lift (fst _ _ ≫ v) (const _)) G w
      (by rw [hG, comp_lift, whiskerRight_fst_assoc, comp_const])
      (by rw [hw, comp_lift, ι₀_fst_assoc, comp_const]) hG₀.symm
    have e : a ≫ u = i ≫ ι₁ ≫ L := by
      rw [← hG₁, ← hL', ← Category.assoc, ι₁_comp, Category.assoc]
    rw [← sq.inl_desc u (ι₁ ≫ L) e]
    refine .base _ (sq.hom_ext ?_ ?_)
    · rw [sq.inl_desc_assoc, hu, comp_lift, comp_const]
    · rw [sq.inr_desc_assoc, Category.assoc, hL, comp_lift, comp_lift, ι₁_fst_assoc, hv,
        comp_const, comp_const]
  | @step k k' _ e H hH h₀ _ ih =>
    intro u hu G hG hG₀ hG₁
    obtain ⟨Hu, hHu, hHu₀⟩ := exists_transport hq u hu e
    have hvw : a ≫ i₂ ≫ v₂ = i ≫ v := by rw [← Category.assoc, sq.w, Category.assoc, hv]
    have : Mono (M ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι) := by
      have : ∀ n, Mono ((M ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι).app n) := fun n ↦ by
        rw [mono_iff_injective]
        rintro ⟨x, s⟩ ⟨x', s'⟩ h
        exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (congrArg Prod.snd h :))
      exact NatTrans.mono_of_mono_app _
    obtain ⟨L, hL, hL', hL₀⟩ := hq.exists_homotopy_lift (M ◁ ∂Δ[1].ι)
      (lift (fst (M ⊗ Δ[1]) Δ[1] ≫ fst _ _ ≫ i ≫ v) (snd _ _ ≫ e.toMap))
      (endsDesc H (a ▷ _ ≫ Hu)) G
      (by
        apply ends_hom_ext
        intro ε
        fin_cases ε
        · change endIncl M 0 ▷ _ ≫ _ = endIncl M 0 ▷ _ ≫ _
          rw [endIncl_zero_endsDesc_assoc, hH, comp_lift, comp_lift, whiskerRight_fst_assoc,
            whiskerRight_snd_assoc, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
            ← Category.assoc (endIncl M 0), (endIncl_whiskerLeft M).1, ι₀_fst_assoc]
        · change endIncl M 1 ▷ _ ≫ _ = endIncl M 1 ▷ _ ≫ _
          rw [endIncl_one_endsDesc_assoc, Category.assoc, hHu, comp_lift, comp_lift, comp_lift,
            whiskerRight_fst_assoc, whiskerRight_snd_assoc, whiskerRight_fst_assoc,
            whiskerRight_snd_assoc, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
            ← Category.assoc (endIncl M 1), (endIncl_whiskerLeft M).2, ι₁_fst_assoc, hvw])
      (by rw [hG, comp_lift, ι₀_fst_assoc, Edge.ι₀_snd_toMap])
      (by
        apply ends_hom_ext'
        intro ε
        fin_cases ε
        · change endIncl M 0 ≫ _ = endIncl M 0 ≫ _
          rw [← Category.assoc (endIncl M 0),
            (endIncl_whiskerLeft M).1, hG₀, ← h₀, ← Category.assoc (endIncl M 0), ← ι₀_comp,
            Category.assoc, endIncl_zero_endsDesc]
        · change endIncl M 1 ≫ _ = endIncl M 1 ≫ _
          rw [← Category.assoc (endIncl M 1),
            (endIncl_whiskerLeft M).2, hG₁, ← Category.assoc (endIncl M 1), ← ι₀_comp,
            Category.assoc, endIncl_one_endsDesc, ← Category.assoc ι₀, ι₀_comp, Category.assoc,
            hHu₀])
    have e₀ : (ι₀ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ L = H := by
      rw [← (endIncl_whiskerLeft M).1, comp_whiskerRight_assoc, hL', endIncl_zero_endsDesc]
    have e₁ : (ι₁ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ L = a ▷ _ ≫ Hu := by
      rw [← (endIncl_whiskerLeft M).2, comp_whiskerRight_assoc, hL', endIncl_one_endsDesc]
    refine .step e Hu hHu hHu₀ (ih (ι₁ ≫ Hu) ?_ (ι₁ ≫ L) ?_ ?_ ?_)
    · rw [Category.assoc, hHu, comp_lift, ι₁_fst_assoc, Edge.ι₁_snd_toMap]
    · rw [Category.assoc, hL, comp_lift, ι₁_fst_assoc, Edge.ι₁_snd_toMap]
    · rw [← e₀, ← Category.assoc, ← Category.assoc, ι₁_comp]
    · rw [← Category.assoc, ← ι₁_comp, Category.assoc, e₁, ← Category.assoc, ι₁_comp,
        Category.assoc]

/-- For a left fibration, all problems on finite pairs are solvable as soon as those on cells
are. -/
theorem solvable_of_cells (hq : leftFibrations q)
    (hcells : ∀ (d : ℕ) (σ : Δ[d] ⟶ B) (k : K _⦋0⦌) (u : (∂Δ[d] : SSet.{u}) ⟶ X),
      u ≫ q = lift (∂Δ[d].ι ≫ σ) (const k) → Solvable q ∂Δ[d].ι σ k u)
    [N.Finite] [Mono i] {u : M ⟶ X} (hu : u ≫ q = lift (i ≫ v) (const k)) :
    Solvable q i v k u := by
  have key : ∀ (S : N.Subcomplex) (k : K _⦋0⦌) (u : (S : SSet.{u}) ⟶ X),
      u ≫ q = lift (S.ι ≫ v) (const k) → Solvable q S.ι v k u := by
    intro S
    refine Subcomplex.induction_cells
      (P := fun S ↦ ∀ (k : K _⦋0⦌) (u : (S : SSet.{u}) ⟶ X),
        u ≫ q = lift (S.ι ≫ v) (const k) → Solvable q S.ι v k u) ?_ ?_ S
    · intro k u hu
      have e : u = (⊤ : N.Subcomplex).ι ≫ (Subcomplex.topIso N).inv ≫ u := by
        rw [← Subcomplex.topIso_hom, Iso.hom_inv_id_assoc]
      rw [e]
      refine .base _ ?_
      rw [Category.assoc, hu, comp_lift, comp_const, ← Subcomplex.topIso_hom,
        Iso.inv_hom_id_assoc]
    · intro S d x hpre hinj ih k u hu
      have sq := Subcomplex.isPushout_preimage_sup_range S (yonedaEquiv.symm x) hinj
      have hcell : Solvable q (S.preimage (yonedaEquiv.symm x)).ι (yonedaEquiv.symm x ≫ v) k
          (Subcomplex.fromPreimage' S (yonedaEquiv.symm x) ≫ u) := by
        have hb : (Subcomplex.fromPreimage' S (yonedaEquiv.symm x) ≫ u) ≫ q =
            lift ((S.preimage (yonedaEquiv.symm x)).ι ≫ yonedaEquiv.symm x ≫ v) (const k) := by
          rw [Category.assoc, hu, comp_lift, comp_const]
          rfl
        revert hb
        generalize (Subcomplex.fromPreimage' S (yonedaEquiv.symm x) ≫ u) = y
        revert y
        rw [hpre]
        exact fun y hy ↦ hcells d _ k y hy
      have h₁ : Solvable q
          (Subcomplex.homOfLE (le_sup_left : S ≤ S ⊔ Subcomplex.range (yonedaEquiv.symm x)))
          ((S ⊔ Subcomplex.range (yonedaEquiv.symm x)).ι ≫ v) k u :=
        Solvable.of_isPushout hq sq rfl (by rw [hu, ← Category.assoc, Subcomplex.homOfLE_ι])
          hcell
      have h₂ := Solvable.comp (j := (S ⊔ Subcomplex.range (yonedaEquiv.symm x)).ι) (w := v)
        rfl h₁ (fun k' z hz ↦ ih k' z hz)
      rwa [Subcomplex.homOfLE_ι] at h₂
  have h := (key (Subcomplex.range i) k (inv (Subcomplex.toRange i) ≫ u) (by
    rw [Category.assoc, hu, comp_lift, comp_const]
    congr 1
    rw [IsIso.inv_comp_eq, ← Category.assoc, Subcomplex.toRange_ι])).precomp (i' := i)
      (Subcomplex.toRange i) (𝟙 N) (by rw [Subcomplex.toRange_ι, Category.comp_id])
  rwa [Category.id_comp, IsIso.hom_inv_id_assoc] at h

end Eventual

end SSet
