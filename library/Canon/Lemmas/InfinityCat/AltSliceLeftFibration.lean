import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# The slice under a diagram is a left fibration

For a quasicategory `C` and a diagram `p : K ⟶ C`, the projection of the slice `C^{p/}` to `C` is
a left fibration (Lurie, *Higher topos theory*, Corollary 2.1.2.2 and Proposition 4.2.1.5).  A
left horn is a retract of the pushout-product of the initial end of the interval with itself, so
it suffices to lift homotopies from their initial end relative to the horn; in the slice these
are extensions of homotopies in `C` whose new edges over first vertices are degenerate, as they
sit at the diagram.

## Main results

* `SSet.leftFibrations_of_homotopy_lift`: homotopy lifting relative to horns gives a left
  fibration.
* `InfinityCat.altSlice.leftFibrations_forget`: the projection of the slice is a left fibration.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace SSet

/-- The retraction of `Δ[1] ⊗ Δ[n + 1]` onto `Δ[n + 1]` that is the identity at the end `1` and
sends the vertex `i + 1` at the end `0` to `i`. -/
def hornRetraction {n : ℕ} (i : Fin (n + 1)) : Δ[1] ⊗ Δ[n + 1] ⟶ (Δ[n + 1] : SSet.{u}) where
  app d := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.mkHom (n := d.unop.len) (m := n + 1)
    { toFun := fun j => if stdSimplex.asOrderHom x.1 j = 0 ∧ stdSimplex.asOrderHom x.2 j = i.succ
        then i.castSucc else stdSimplex.asOrderHom x.2 j
      monotone' := fun a b hab => by
        have h₁ := Fin.le_def.1 ((stdSimplex.asOrderHom x.1).monotone hab)
        have h₂ := Fin.le_def.1 ((stdSimplex.asOrderHom x.2).monotone hab)
        simp only [Fin.le_def]
        split_ifs with ha hb hb
        · exact le_rfl
        · rw [ha.2] at h₂
          simp only [Fin.val_succ] at h₂
          simp only [Fin.val_castSucc]
          omega
        · obtain ⟨hb₁, hb₂⟩ := hb
          rw [hb₂] at h₂
          rw [hb₁] at h₁
          simp only [Fin.val_succ] at h₂
          simp only [Fin.val_castSucc]
          have ha' : stdSimplex.asOrderHom x.2 a ≠ i.succ := fun e => ha
            ⟨Fin.ext (by simpa using h₁), e⟩
          by_contra hc
          refine ha' (Fin.ext ?_)
          simp only [Fin.val_succ]
          omega
        · exact h₂ })
  naturality d d' φ := rfl

/-- A map that lifts homotopies from their initial end, relative to any subcomplex of a simplex,
is a left fibration. -/
theorem leftFibrations_of_homotopy_lift {X S : SSet.{u}} (q : X ⟶ S)
    (h : ∀ (n : ℕ) (A : (Δ[n + 1] : SSet.{u}).Subcomplex) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X)
      (w : Δ[n + 1] ⟶ X) (v : Δ[1] ⊗ Δ[n + 1] ⟶ S), g ≫ q = Δ[1] ◁ A.ι ≫ v →
      w ≫ q = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ v →
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w →
      ∃ l : Δ[1] ⊗ Δ[n + 1] ⟶ X, Δ[1] ◁ A.ι ≫ l = g ∧
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l = w ∧ l ≫ q = v) :
    leftFibrations q := by
  intro _ _ _ ⟨k, hk⟩
  rename_i n
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hk)
  refine ⟨fun {σ τ} sq => ?_⟩
  let z₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let z₁ : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let r := hornRetraction.{u} i
  have hA : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ (Λ[n + 1, i.castSucc]).ι ≫ r) ≤
      Λ[n + 1, i.castSucc] := by
    rintro d _ ⟨⟨t, z, hz⟩, rfl⟩
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at hz ⊢
    obtain ⟨j, hj⟩ := hz
    refine ⟨j, ?_⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists] at hj ⊢
    refine ⟨fun a => ?_, hj.2⟩
    change (if _ ∧ _ then _ else _) ≠ j
    split_ifs
    exacts [fun e => hj.2 e.symm, hj.1 a]
  have hw : Subcomplex.range (lift (SSet.const z₀) (𝟙 Δ[n + 1]) ≫ r) ≤ Λ[n + 1, i.castSucc] := by
    rintro d _ ⟨z, rfl⟩
    rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
    refine ⟨i.succ, ?_⟩
    simp only [Set.mem_union, Set.mem_singleton_iff, not_or, Set.mem_range, not_exists]
    refine ⟨fun a => ?_, (Fin.castSucc_lt_succ).ne'⟩
    change (if (0 : Fin 2) = 0 ∧ stdSimplex.asOrderHom z a = i.succ then i.castSucc
      else stdSimplex.asOrderHom z a) ≠ i.succ
    split_ifs with hc
    exacts [(Fin.castSucc_lt_succ).ne, fun e => hc ⟨rfl, e⟩]
  obtain ⟨l, hl₁, -, hl₃⟩ := h n Λ[n + 1, i.castSucc] (Subcomplex.lift _ hA ≫ σ)
    (Subcomplex.lift _ hw ≫ σ) (r ≫ τ)
    (by rw [Category.assoc, sq.w, Subcomplex.lift_ι_assoc, Category.assoc])
    (by rw [Category.assoc, sq.w, Subcomplex.lift_ι_assoc, Category.assoc])
    (by
      rw [← Category.assoc, ← Category.assoc]
      congr 1)
  refine ⟨⟨⟨lift (SSet.const z₁) (𝟙 _) ≫ l, ?_, ?_⟩⟩⟩
  · have : (Λ[n + 1, i.castSucc]).ι ≫ lift (SSet.const z₁) (𝟙 Δ[n + 1]) =
        lift (SSet.const z₁) (𝟙 _) ≫ (Δ[1] : SSet.{u}) ◁ (Λ[n + 1, i.castSucc]).ι := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [reassoc_of% this, hl₁, ← Category.assoc]
    refine (congrArg (· ≫ σ) ?_).trans (Category.id_comp σ)
    ext d ⟨z, hz⟩
    refine Subtype.ext (stdSimplex.ext _ _ fun a => ?_)
    change (if (1 : Fin 2) = 0 ∧ stdSimplex.asOrderHom z a = i.succ then i.castSucc
      else stdSimplex.asOrderHom z a) = stdSimplex.asOrderHom z a
    exact if_neg fun hc => absurd hc.1 (by decide)
  · rw [Category.assoc, hl₃, ← Category.assoc]
    refine (congrArg (· ≫ τ) ?_).trans (Category.id_comp τ)
    ext d z
    refine stdSimplex.ext _ _ fun a => ?_
    change (if (1 : Fin 2) = 0 ∧ stdSimplex.asOrderHom z a = i.succ then i.castSucc
      else stdSimplex.asOrderHom z a) = stdSimplex.asOrderHom z a
    exact if_neg fun hc => absurd hc.1 (by decide)

end SSet

namespace InfinityCat.altSlice

open SSet

variable {K C : SSet.{u}}

/-- The apex map of a map to the slice is its composite with the projection. -/
theorem lift_forget' {p : K ⟶ C} {Z : SSet.{u}} (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C)
    (h₀ : ι₀ ≫ G = fst K Z ≫ p) (h₁ : ι₁ ≫ G = snd K Z ≫ v) :
    lift G v h₀ h₁ ≫ forget p = v := by
  ext d y
  exact (SSet.yonedaEquiv_comp ((SSet.yonedaEquiv (n := d.unop)).symm y) v).trans
    (congrArg (v.app d) ((SSet.yonedaEquiv (n := d.unop)).apply_symm_apply y))

/-- The projection of the slice of a quasicategory under a diagram is a left fibration. -/
theorem leftFibrations_forget [Quasicategory C] (p : K ⟶ C) :
    leftFibrations (forget p) := by
  refine leftFibrations_of_homotopy_lift _ fun n A g w v hg hw hgw => ?_
  obtain ⟨G, vA, hG₀, hG₁, rfl⟩ := exists_lift_eq g
  obtain ⟨W, vW, hW₀, hW₁, rfl⟩ := exists_lift_eq w
  rw [lift_forget'] at hg hw
  subst hg hw
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  rw [comp_lift, comp_lift] at hgw
  obtain ⟨hGW, -⟩ := eq_of_lift_eq hgw
  let S : (K ⊗ (Δ[1] ⊗ Δ[n + 1])).Subcomplex := A.preimage (snd _ _ ≫ snd _ _)
  let e : (S : SSet.{u}) ⟶ K ⊗ (Δ[1] ⊗ (A : SSet.{u})) :=
    CartesianMonoidalCategory.lift (S.ι ≫ fst _ _) (CartesianMonoidalCategory.lift
      (S.ι ≫ snd _ _ ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _ ≫ snd _ _) (by
        rintro d _ ⟨q, rfl⟩
        exact q.2)))
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S ((e ▷ Δ[1]) ≫ G) (fst _ _ ≫ p) (snd _ _ ≫ v)
    (by rw [ι₀_comp_assoc, hG₀]; rfl) (by rw [ι₁_comp_assoc, hG₁]; rfl)
  let B : SSet.{u} := (K ⊗ Δ[n + 1]) ⊗ Δ[1]
  let A' : B.Subcomplex :=
    (A.preimage (snd K Δ[n + 1])).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  let r : Δ[1] ⊗ B ⟶ (K ⊗ (Δ[1] ⊗ Δ[n + 1])) ⊗ Δ[1] :=
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)))
      (snd _ _ ≫ snd _ _)
  have hr : Subcomplex.range ((Δ[1] : SSet.{u}) ◁ A'.ι ≫ r) ≤
      S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) := by
    rintro d _ ⟨⟨s, ⟨⟨k, y⟩, t⟩, hy⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 hy)
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2),
      endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := fun d j =>
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  have hA' : ∀ b : B _⦋0⦌, b ∈ A'.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))
  obtain ⟨l, hl, hl₀⟩ := HomInitial.exists_extension_zero A' hA' (Subcomplex.lift _ hr ≫ f) W
    (by
      ext d ⟨⟨⟨k, y⟩, t⟩, hy⟩
      change f.app d ⟨((k, ((SSet.const z : (A' : SSet.{u}) ⟶ Δ[1]).app d ⟨((k, y), t), hy⟩, y)),
        t), _⟩ = W.app d ((k, y), t)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hy with h | h
      · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        fin_cases j
        · exact (hf₀ d _ rfl).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hW₀ d)
            ((k, y) : (K ⊗ Δ[n + 1]).obj d)).symm
        · exact (hf₁ d _ rfl).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hW₁ d)
            ((k, y) : (K ⊗ Δ[n + 1]).obj d)).symm
      · exact (hfG d ⟨((k, ((SSet.const z : (A' : SSet.{u}) ⟶ Δ[1]).app d ⟨((k, y), t), hy⟩, y)),
          t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)⟩ h).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hGW d)
          (((k, ⟨y, h⟩), t) : ((K ⊗ (A : SSet.{u})) ⊗ Δ[1]).obj d)))
    fun m b _ hb => by
      have ht : b.2 0 = 0 := by
        by_contra h
        refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
        rw [show b.2 = endSimplex _ 1 from stdSimplex.ext _ _ fun i => ?_]
        · exact hends _ 1
        · have hle : (b.2 0).val ≤ (b.2 i).val :=
            Fin.le_def.1 ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i))
          have h' : (b.2 0).val = 1 := by
            have := (b.2 0).isLt
            rw [Fin.ext_iff] at h
            simp at h
            omega
          change b.2 i = 1
          exact Fin.ext (by have := (b.2 i).isLt; simp; omega)
      refine ⟨p.app _ (K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1.1), ?_⟩
      refine (hf₀ _ _ (stdSimplex.ext _ _ fun _ => ?_)).trans ?_
      · exact ht
      · change p.app _ _ = C.σ 0 _
        rw [← SSet.σ_naturality_apply]
        exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => p.app _
          (K.map r.op (K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1.1)))
          (Subsingleton.elim _ _)
  let R : (K ⊗ (Δ[1] ⊗ Δ[n + 1])) ⊗ Δ[1] ⟶ Δ[1] ⊗ B :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _)
        (fst _ _ ≫ snd _ _ ≫ snd _ _)) (snd _ _))
  have hlf : ∀ d (k : K.obj d) (s : (Δ[1] : SSet.{u}).obj d) (y : (Δ[n + 1] : SSet.{u}).obj d)
      (t : (Δ[1] : SSet.{u}).obj d) (hy : ((k, y), t) ∈ A'.obj d),
      (R ≫ l).app d (((k, (s, y)), t)) = f.app d ⟨((k, (s, y)), t),
        (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 hy)⟩ :=
    fun d k s y t hy =>
      congrArg (fun ψ => ψ.app d ((s, ⟨((k, y), t), hy⟩) : (Δ[1] ⊗ (A' : SSet.{u})).obj d)) hl
  have hend : ∀ d (k : K.obj d) (y : (Δ[n + 1] : SSet.{u}).obj d) (j : Fin 2),
      ((k, y), endSimplex d j) ∈ A'.obj d := fun d k y j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d j))
  refine ⟨lift (R ≫ l) v ?_ ?_, ?_, ?_, lift_forget' _ _ _ _⟩
  · ext d ⟨k, s, y⟩
    exact (hlf d k s y _ (hend d k y 0)).trans (hf₀ d _ rfl)
  · ext d ⟨k, s, y⟩
    exact (hlf d k s y _ (hend d k y 1)).trans (hf₁ d _ rfl)
  · rw [comp_lift]
    congr 1
    ext d ⟨⟨k, s, y⟩, t⟩
    exact (hlf d k s y.1 t ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.2))).trans
      (hfG d ⟨((k, (s, y.1)), t), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr y.2)⟩ y.2)
  · rw [comp_lift]
    congr 1

end InfinityCat.altSlice
