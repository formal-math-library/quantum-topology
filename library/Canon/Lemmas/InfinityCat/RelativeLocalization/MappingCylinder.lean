import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankNat
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The mapping cylinder of a monomorphism

For a simplicial subset `A` of `F` the cylinder of `A` consists of the simplices of `F ⊗ Δ[1]`
whose part over the vertex `0` lies in `A`.  It is the nerve of the diagram `A ⟶ F` relative to
`[1]`, and contains the mapping cylinder `A ⊗ Δ[1] ∪ F ⊗ {1}`.  The inclusion is inner anodyne:
a simplex `(τ, b)` outside the mapping cylinder, whose last vertex over `0` is at `k`, is paired
with the simplex that repeats that vertex over `1` (compare Lurie, *Higher topos theory*,
Proposition 3.2.2.7).

## Main definitions and results

* `InfinityCat.RelativeLocalization.cylinder A`, `InfinityCat.RelativeLocalization.cylinderBase A`.
* `InfinityCat.RelativeLocalization.innerAnodyneExtensions_cylinderBase`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

variable {F : SSet.{u}} (A : F.Subcomplex)

/-- The simplices of `F ⊗ Δ[1]` whose restrictions over the vertex `0` lie in `A`. -/
def cylinder : (F ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj m := {x | ∀ ⦃l : SimplexCategoryᵒᵖ⦄ (θ : m ⟶ l),
    (∀ i, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ x.2) i = 0) → F.map θ x.1 ∈ A.obj l}
  map θ x hx l φ h := by
    change ∀ i, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ ((Δ[1] : SSet.{u}).map θ x.2)) i = 0
      at h
    change F.map φ (F.map θ x.1) ∈ A.obj l
    rw [← Functor.map_comp_apply] at h ⊢
    exact hx (θ ≫ φ) h

/-- The mapping cylinder `A ⊗ Δ[1] ∪ F ⊗ {1}`. -/
def cylinderBase : (F ⊗ Δ[1] : SSet.{u}).Subcomplex where
  obj m := {x | x.1 ∈ A.obj m ∨ ∀ i, stdSimplex.asOrderHom x.2 i = 1}
  map θ _ hx := hx.imp (fun h => A.map θ h) fun h _ => h _

/-- The mapping cylinder lies in the cylinder. -/
theorem cylinderBase_le : cylinderBase A ≤ cylinder A := by
  rintro m x (h | h) l θ hθ
  · exact A.map θ h
  · exact absurd ((h _).symm.trans (hθ 0)) (by decide)

/-- The vertex of `Δ[1]` at each position of a simplex that is over `0` up to `c`. -/
def cut {n : ℕ} (c : Fin (n + 1)) : (Δ[1] : SSet.{u}) _⦋n⦌ :=
  stdSimplex.objMk ⟨fun i => if i ≤ c then 0 else 1, fun i j hij => by
    dsimp only
    split_ifs with h₁ h₂
    exacts [le_rfl, Fin.zero_le _, absurd (hij.trans ‹j ≤ c›) h₁, le_rfl]⟩

theorem cut_apply {n : ℕ} (c i : Fin (n + 1)) :
    stdSimplex.asOrderHom (cut.{u} c) i = if i ≤ c then 0 else 1 :=
  rfl

theorem cut_injective {n : ℕ} {c c' : Fin (n + 1)} (h : cut.{u} c = cut c') : c = c' := by
  have h₁ := congrArg (fun b => stdSimplex.asOrderHom b c) h
  have h₂ := congrArg (fun b => stdSimplex.asOrderHom b c') h
  simp only [cut_apply, le_refl, if_true] at h₁ h₂
  refine le_antisymm (not_not.1 fun hc => ?_) (not_not.1 fun hc => ?_)
  · simp [hc] at h₁
  · simp [hc] at h₂

/-- The initial segment up to a position. -/
def initialSegment {n : ℕ} (c : Fin (n + 1)) : ⦋(c : ℕ)⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i, Nat.lt_of_lt_of_le i.isLt c.isLt⟩, fun _ _ h => h⟩

/-- A simplex cut at `c` is in the cylinder when its part up to `c` is in `A`. -/
theorem mem_cylinder_cut_iff {n : ℕ} (τ : F _⦋n⦌) (c : Fin (n + 1)) :
    ((τ, cut c) : (F ⊗ Δ[1] : SSet.{u}) _⦋n⦌) ∈ (cylinder A).obj (op ⦋n⦌) ↔
      F.map (initialSegment c).op τ ∈ A.obj (op ⦋(c : ℕ)⦌) := by
  refine ⟨fun h => h (initialSegment c).op fun i => ?_, fun h l θ hθ => ?_⟩
  · change stdSimplex.asOrderHom (cut.{u} c) ((initialSegment c).toOrderHom i) = 0
    rw [cut_apply, if_pos]
    exact Fin.le_def.2 (Nat.lt_succ_iff.1 i.isLt)
  · have hle : ∀ i, θ.unop.toOrderHom i ≤ c := fun i => by
      by_contra hi
      have := hθ i
      change stdSimplex.asOrderHom (cut.{u} c) (θ.unop.toOrderHom i) = 0 at this
      rw [cut_apply, if_neg hi] at this
      exact absurd this (by decide)
    let ψ : l.unop ⟶ ⦋(c : ℕ)⦌ := SimplexCategory.Hom.mk
      ⟨fun i => ⟨θ.unop.toOrderHom i, Nat.lt_succ_of_le (hle i)⟩,
        fun i j hij => θ.unop.toOrderHom.monotone hij⟩
    have hψ : θ = (initialSegment c).op ≫ ψ.op :=
      Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => rfl)))
    rw [hψ, Functor.map_comp_apply]
    exact A.map ψ.op h

/-- A simplex of the cylinder outside the mapping cylinder is cut before its last vertex. -/
theorem exists_cut {n : ℕ} {x : (F ⊗ Δ[1] : SSet.{u}) _⦋n⦌} (hx : x ∈ (cylinder A).obj (op ⦋n⦌))
    (hx' : x ∉ (cylinderBase A).obj (op ⦋n⦌)) : ∃ c : Fin n, x.2 = cut c.castSucc := by
  classical
  let s := Finset.univ.filter fun i : Fin (n + 1) => stdSimplex.asOrderHom x.2 i = 0
  have hs : s.Nonempty := by
    by_contra hs
    refine hx' (Or.inr fun i => Fin.eq_one_of_ne_zero _ fun hi => hs ⟨i, ?_⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  have hmax := (Finset.mem_filter.1 (s.max'_mem hs)).2
  have hb : ∀ i, stdSimplex.asOrderHom x.2 i = if i ≤ s.max' hs then 0 else 1 := fun i => by
    split_ifs with hi
    · exact le_antisymm (((stdSimplex.asOrderHom x.2).monotone hi).trans_eq hmax) (Fin.zero_le _)
    · exact Fin.eq_one_of_ne_zero _ fun h =>
        hi (s.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  obtain ⟨c, hc⟩ := Fin.exists_castSucc_eq.2 (show s.max' hs ≠ Fin.last n from fun hlast => by
    refine hx' (Or.inl ?_)
    have := hx (𝟙 _) fun i => by
      rw [CategoryTheory.Functor.map_id_apply]
      exact (hb i).trans (if_pos (hlast ▸ Fin.le_last _))
    rwa [CategoryTheory.Functor.map_id_apply] at this)
  exact ⟨c, stdSimplex.ext _ _ fun i => (hb i).trans (by rw [← hc]; rfl)⟩

/-- A nondegenerate simplex is no degeneracy along another arrow. -/
theorem eq_of_σ_eq_σ {n : ℕ} {τ : F _⦋n⦌} (hτ : τ ∈ F.nonDegenerate n) {k i : Fin (n + 1)}
    {y : F _⦋n⦌} (h : F.σ k τ = F.σ i y) : i = k := by
  obtain ⟨m, f, hf, z, rfl⟩ := F.exists_nonDegenerate y
  have h' : F.σ k τ = F.map (SimplexCategory.σ i ≫ f).op z.1 := by
    rw [op_comp, Functor.map_comp_apply]
    exact h
  obtain rfl := F.unique_nonDegenerate_dim (F.σ k τ) (SimplexCategory.σ k) ⟨τ, hτ⟩ rfl
    (SimplexCategory.σ i ≫ f) z h'
  have e := F.unique_nonDegenerate_map (F.σ k τ) (SimplexCategory.σ k) ⟨τ, hτ⟩ rfl
    (SimplexCategory.σ i ≫ f) z h'
  have hval : Fin.predAbove k i.castSucc = Fin.predAbove k i.succ := by
    have h₁ := SimplexCategory.congr_toOrderHom_apply e i.castSucc
    have h₂ := SimplexCategory.congr_toOrderHom_apply e i.succ
    change k.predAbove i.castSucc = f.toOrderHom (i.predAbove i.castSucc) at h₁
    change k.predAbove i.succ = f.toOrderHom (i.predAbove i.succ) at h₂
    rw [Fin.predAbove_castSucc_self] at h₁
    rw [Fin.predAbove_succ_self] at h₂
    exact h₁.trans h₂.symm
  rcases lt_trichotomy i k with h₁ | h₁ | h₁
  · rw [Fin.predAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 h₁.le),
      Fin.predAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h₁)] at hval
    have := congrArg Fin.val hval
    simp at this
  · exact h₁
  · rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 h₁),
      Fin.predAbove_of_castSucc_lt _ _
        ((Fin.castSucc_lt_castSucc_iff.2 h₁).trans i.castSucc_lt_succ)] at hval
    have := congrArg Fin.val hval
    simp at this
    omega

/-- A nondegenerate simplex of `F` outside `A`, with a vertex `k` before the last one up to which
it lies in `A`. -/
structure Cell : Type u where
  /-- the dimension -/
  n : ℕ
  /-- the simplex -/
  τ : F _⦋n⦌
  /-- the last position over `0` -/
  k : Fin n
  nonDegenerate : τ ∈ F.nonDegenerate n
  notMem : τ ∉ A.obj (op ⦋n⦌)
  mem : F.map (initialSegment k.castSucc).op τ ∈ A.obj (op ⦋(k.castSucc : ℕ)⦌)

namespace Cell

variable {A} (s : Cell A)

/-- The simplex that repeats the vertex `k` over `1`. -/
abbrev top : (F ⊗ Δ[1] : SSet.{u}) _⦋s.n + 1⦌ :=
  (F.σ s.k.castSucc s.τ, cut s.k.castSucc.castSucc)

/-- The position that is removed. -/
abbrev index : Fin (s.n + 2) :=
  s.k.castSucc.succ

/-- The face without the repeated vertex. -/
theorem δ_top : (F ⊗ Δ[1] : SSet.{u}).δ s.index s.top = (s.τ, cut s.k.castSucc) := by
  refine Prod.ext (F.δ_comp_σ_succ_apply s.k.castSucc s.τ) (stdSimplex.ext _ _ fun i => ?_)
  change (if s.k.castSucc.succ.succAbove i ≤ s.k.castSucc.castSucc then (0 : Fin 2) else 1) =
    if i ≤ s.k.castSucc then 0 else 1
  refine if_congr ?_ rfl rfl
  rcases le_or_gt i s.k.castSucc with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 h),
      Fin.castSucc_le_castSucc_iff]
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 h)]
    exact iff_of_false (fun h' => absurd (h'.trans_lt (Fin.castSucc_lt_castSucc_iff.2 h))
      (not_lt.2 i.castSucc_le_succ)) (not_le.2 h)

theorem top_mem : s.top ∈ (cylinder A).obj (op ⦋s.n + 1⦌) := by
  refine (mem_cylinder_cut_iff A _ _).2 ?_
  have e : initialSegment s.k.castSucc.castSucc ≫ SimplexCategory.σ s.k.castSucc =
      initialSegment s.k.castSucc := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
    change Fin.predAbove s.k.castSucc _ = _
    rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.2 (Nat.lt_succ_iff.1 i.isLt))]
    exact Fin.ext rfl))
  rw [SimplicialObject.σ, ← Functor.map_comp_apply, ← op_comp, e]
  exact s.mem

theorem face_notMem :
    ((s.τ, cut s.k.castSucc) : (F ⊗ Δ[1] : SSet.{u}) _⦋s.n⦌) ∉
      (cylinderBase A).obj (op ⦋s.n⦌) := by
  rintro (h | h)
  · exact s.notMem h
  · have := h 0
    rw [cut_apply, if_pos (Fin.zero_le _)] at this
    exact absurd this (by decide)

theorem top_notMem : s.top ∉ (cylinderBase A).obj (op ⦋s.n + 1⦌) := fun h =>
  s.face_notMem (s.δ_top ▸ (cylinderBase A).map (SimplexCategory.δ s.index).op h)

theorem top_nonDegenerate : s.top ∈ (F ⊗ Δ[1] : SSet.{u}).nonDegenerate (s.n + 1) := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  rintro ⟨i, y, hy⟩
  obtain rfl := eq_of_σ_eq_σ s.nonDegenerate (congrArg Prod.fst hy).symm
  have h₁ := congrArg (fun z : (F ⊗ Δ[1] : SSet.{u}) _⦋s.n + 1⦌ =>
    (stdSimplex.asOrderHom z.2 s.k.castSucc.castSucc,
      stdSimplex.asOrderHom z.2 s.k.castSucc.succ)) hy
  change (stdSimplex.asOrderHom y.2 (Fin.predAbove s.k.castSucc s.k.castSucc.castSucc),
    stdSimplex.asOrderHom y.2 (Fin.predAbove s.k.castSucc s.k.castSucc.succ)) = _ at h₁
  rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self] at h₁
  simp only [Prod.mk.injEq, cut_apply, le_refl, if_true] at h₁
  rw [if_neg (not_le.2 Fin.castSucc_lt_succ)] at h₁
  exact absurd (h₁.1.symm.trans h₁.2) (by decide)

/-- A face of the top simplex other than the two at the repeated vertex is degenerate in `F`. -/
theorem δ_σ_mem_degenerate {j : Fin (s.n + 2)} (h₁ : j ≠ s.k.castSucc.castSucc)
    (h₂ : j ≠ s.index) : F.δ j (F.σ s.k.castSucc s.τ) ∈ F.degenerate s.n := by
  obtain ⟨n, τ, k, _, _, _⟩ := s
  obtain _ | n := n
  · exact k.elim0
  rcases lt_or_gt_of_ne h₁ with hlt | hgt
  · obtain ⟨q, rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hlt)
    obtain ⟨k', hk'⟩ := Fin.exists_succ_eq.2 (show k.castSucc ≠ 0 from fun h => by
      simp [h] at hlt)
    rw [← hk']
    rw [F.δ_comp_σ_of_le_apply (by
      rw [← hk', Fin.castSucc_lt_castSucc_iff] at hlt
      exact Fin.le_castSucc_iff.2 hlt)]
    exact σ_mem_degenerate _ _ _
  · obtain ⟨q, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt hgt)
    have hlt : k.castSucc < q := lt_of_le_of_ne (Fin.castSucc_lt_succ_iff.1 hgt)
      fun h => h₂ (congrArg Fin.succ h.symm)
    rw [F.δ_comp_σ_of_gt_apply (by exact hlt)]
    exact σ_mem_degenerate _ _ _

/-- A face of the top simplex with nondegenerate first component is at the repeated vertex. -/
theorem face_index {τ' : F _⦋s.n⦌} (hτ' : τ' ∈ F.nonDegenerate s.n) {c : Fin (s.n + 1)}
    {j : Fin (s.n + 2)} (h : (F ⊗ Δ[1] : SSet.{u}).δ j s.top = (τ', cut c)) :
    (j = s.index ∧ τ' = s.τ ∧ c = s.k.castSucc) ∨ (c : ℕ) < s.k := by
  by_cases h₂ : j = s.index
  · subst h₂
    rw [s.δ_top] at h
    exact Or.inl ⟨rfl, (congrArg Prod.fst h).symm,
      (cut_injective (congrArg Prod.snd h)).symm⟩
  refine Or.inr ?_
  obtain rfl : j = s.k.castSucc.castSucc := by
    by_contra h₁
    exact (mem_nonDegenerate_iff_notMem_degenerate _ _).1 hτ'
      ((show F.δ j (F.σ s.k.castSucc s.τ) = τ' from congrArg Prod.fst h) ▸
        s.δ_σ_mem_degenerate h₁ h₂)
  have hv := congrArg (fun z => stdSimplex.asOrderHom z s.k.castSucc) (congrArg Prod.snd h)
  change (if s.k.castSucc.castSucc.succAbove s.k.castSucc ≤ s.k.castSucc.castSucc
    then (0 : Fin 2) else 1) = _ at hv
  rw [Fin.succAbove_castSucc_self, if_neg (not_le.2 Fin.castSucc_lt_succ), cut_apply] at hv
  split_ifs at hv with hc
  · exact absurd hv (by decide)
  · exact Fin.lt_def.1 (not_le.1 hc)

theorem eq_of_data {t : Cell A} (hn : s.n = t.n) (hτ : HEq s.τ t.τ) (hk : (s.k : ℕ) = t.k) :
    s = t := by
  obtain ⟨n, τ, k, _, _, _⟩ := s
  obtain ⟨n', τ', k', _, _, _⟩ := t
  obtain rfl : n = n' := hn
  obtain rfl := eq_of_heq hτ
  obtain rfl := Fin.ext hk
  rfl

/-- The top simplex in the cylinder. -/
abbrev simplex : (cylinder A : SSet.{u}) _⦋s.n + 1⦌ :=
  ⟨s.top, s.top_mem⟩

theorem mk_δ_injective {s t : Cell A}
    (h : (S.mk ((cylinder A : SSet.{u}).δ s.index s.simplex) : (cylinder A : SSet.{u}).S) =
      S.mk ((cylinder A : SSet.{u}).δ t.index t.simplex)) : s = t := by
  have hs := s.δ_top
  have ht := t.δ_top
  have hn : s.n = t.n := congrArg S.dim h
  refine s.eq_of_data hn ?_ ?_
  all_goals
    obtain ⟨n, τ, k, h₁, h₂, h₃⟩ := s
    obtain ⟨n', τ', k', h₁', h₂', h₃'⟩ := t
    obtain rfl : n = n' := hn
    have e := congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))
    have e' : ((τ, cut k.castSucc) : (F ⊗ Δ[1] : SSet.{u}) _⦋n⦌) = (τ', cut k'.castSucc) :=
      hs.symm.trans (e.trans ht)
  · exact heq_of_eq (congrArg Prod.fst e')
  · exact congrArg (fun c : Fin n => (c : ℕ))
      (Fin.castSucc_injective _ (cut_injective (congrArg Prod.snd e')))

end Cell

/-- The pairing of the simplices of the cylinder outside the mapping cylinder. -/
noncomputable def pairingCore :
    ((cylinderBase A).preimage (cylinder A).ι).PairingCore where
  ι := Cell A
  dim s := s.n
  simplex s := s.simplex
  index s := s.index
  nonDegenerate₁ s := (Subcomplex.mem_nonDegenerate_iff _ _).2 s.top_nonDegenerate
  nonDegenerate₂ s := (Subcomplex.mem_nonDegenerate_iff _ _).2 (by
    change (F ⊗ Δ[1] : SSet.{u}).δ s.index s.top ∈ _
    rw [s.δ_top]
    exact (mem_nonDegenerate_iff_notMem_degenerate _ _).2 fun h => (mem_nonDegenerate_iff_notMem_degenerate _ _).1 s.nonDegenerate
      (degenerate_app_apply h (fst F Δ[1])))
  notMem₁ s := s.top_notMem
  notMem₂ s h := s.face_notMem (s.δ_top ▸ h)
  injective_type₁' {s t} h := by
    have hn : s.n = t.n := Nat.succ_injective (congrArg S.dim h)
    obtain ⟨n, τ, k, h₁, h₂, h₃⟩ := s
    obtain ⟨n', τ', k', h₁', h₂', h₃'⟩ := t
    obtain rfl : n = n' := hn
    have e := congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))
    obtain rfl : k = k' := Fin.castSucc_injective _ (Fin.castSucc_injective _
      (cut_injective (congrArg Prod.snd e)))
    obtain rfl : τ = τ' := by
      simpa only [δ_comp_σ_succ_apply] using
        congrArg (F.δ k.castSucc.succ) (congrArg Prod.fst e)
    rfl
  injective_type₂' h := Cell.mk_δ_injective h
  type₁_ne_type₂' s t h := by
    have hn : s.n + 1 = t.n := congrArg S.dim h
    have hd := t.δ_top
    obtain ⟨n, τ, k, h₁, h₂, h₃⟩ := s
    obtain ⟨n', τ', k', h₁', h₂', h₃'⟩ := t
    obtain rfl : n + 1 = n' := hn
    have e := (congrArg Subtype.val (eq_of_heq (congr_arg_heq S.simplex h))).trans hd
    refine (mem_nonDegenerate_iff_notMem_degenerate _ _).1 h₁' ?_
    rw [← show F.σ k.castSucc τ = τ' from congrArg Prod.fst e]
    exact σ_mem_degenerate _ _ _
  surjective' z := by
    obtain ⟨d, x, hnd, hx, rfl⟩ := z.mk_surjective
    obtain ⟨⟨τ, b⟩, hmem⟩ := x
    replace hnd := (mem_nonDegenerate_iff_notMem_degenerate _ _).1
      ((Subcomplex.mem_nonDegenerate_iff _ _).1 hnd)
    obtain ⟨c, hc⟩ := exists_cut A hmem hx
    obtain rfl : b = cut c.castSucc := hc
    have hzero := (mem_cylinder_cut_iff A τ c.castSucc).1 hmem
    have hτA : τ ∉ A.obj (op ⦋d⦌) := fun h => hx (Or.inl h)
    obtain _ | n := d
    · exact c.elim0
    -- the simplices that only repeat a vertex on one side are degenerate
    have hrep : ∀ (i : Fin (n + 1)) (t : F _⦋n⦌), F.σ i t = τ → i = c := fun i t hit => by
      by_contra hne
      refine hnd ?_
      rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
      refine ⟨i, (t, (Δ[1] : SSet.{u}).δ i.castSucc (cut c.castSucc)),
        Prod.ext hit (stdSimplex.ext _ _ fun p => ?_)⟩
      change (if i.castSucc.succAbove (i.predAbove p) ≤ c.castSucc then (0 : Fin 2) else 1) =
        if p ≤ c.castSucc then 0 else 1
      refine if_congr ?_ rfl rfl
      by_cases hp : p = i.castSucc
      · subst hp
        rw [Fin.predAbove_castSucc_self, Fin.succAbove_castSucc_self,
          Fin.succ_le_castSucc_iff, Fin.castSucc_le_castSucc_iff]
        exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
      · rw [Fin.succAbove_predAbove hp]
    by_cases hτ : τ ∈ Set.range (F.σ c)
    · obtain ⟨t, rfl⟩ := hτ
      have htA : t ∉ A.obj (op ⦋n⦌) := fun h => hτA (A.map (SimplexCategory.σ c).op h)
      have hseg : initialSegment c.castSucc ≫ SimplexCategory.σ c = initialSegment c :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          change Fin.predAbove c _ = _
          rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_def.2 (Nat.lt_succ_iff.1 i.isLt))]
          exact Fin.ext rfl))
      have hzero' : F.map (initialSegment c).op t ∈ A.obj (op ⦋(c : ℕ)⦌) := by
        rwa [← hseg, op_comp, Functor.map_comp_apply]
      obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (show c ≠ Fin.last n from fun hlast => by
        subst hlast
        refine htA ?_
        rw [show initialSegment (Fin.last n) = 𝟙 ⦋n⦌ from
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext rfl))] at hzero'
        exact (show F.map (𝟙 (op ⦋n⦌)) t = t from F.map_id_apply _ t) ▸ hzero')
      have htnd : t ∈ F.nonDegenerate n := by
        rw [mem_nonDegenerate_iff_notMem_degenerate]
        intro hdeg
        obtain _ | n := n
        · exact k.elim0
        rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hdeg
        obtain ⟨j, r, rfl⟩ := hdeg
        rcases lt_or_ge j k with hjk | hjk
        · obtain ⟨k', hk'⟩ := Fin.exists_succ_eq.2 (show k.castSucc ≠ 0 from fun h => by
            simp only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero] at hjk h; omega)
          have hjk' : j ≤ k' := Fin.le_def.2 (by
            have := Fin.lt_def.1 hjk; have := congrArg Fin.val hk'; simp at this; omega)
          have h := hrep j.castSucc (F.σ k' r)
            ((F.σ_comp_σ_apply hjk' r).trans (by rw [hk']))
          exact absurd (congrArg Fin.val h) (by have := Fin.lt_def.1 hjk; simp; omega)
        · have h := hrep j.succ (F.σ k r) (F.σ_comp_σ_apply hjk r).symm
          exact absurd (congrArg Fin.val h) (by have := Fin.le_def.1 hjk; simp; omega)
      exact ⟨⟨n, t, k, htnd, htA, hzero'⟩, Or.inl rfl⟩
    · have hτnd : τ ∈ F.nonDegenerate (n + 1) := by
        rw [mem_nonDegenerate_iff_notMem_degenerate, degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
        rintro ⟨i, t, ht⟩
        exact hτ (hrep i t ht ▸ ⟨t, ht⟩)
      let s : Cell A := ⟨n + 1, τ, c, hτnd, hτA, hzero⟩
      exact ⟨s, Or.inr (congrArg S.mk (Subtype.ext s.δ_top.symm))⟩

instance : (pairingCore A).IsInner where
  ne_zero s := Fin.succ_ne_zero (n := s.n + 1) s.k.castSucc
  ne_last s h := Fin.castSucc_ne_last s.k (Fin.succ_injective _ (h.trans (Fin.succ_last _).symm))

instance : (pairingCore A).IsProper where
  isUniquelyCodimOneFace s := by
    refine (S.IsUniquelyCodimOneFace.iff _ _).2 ⟨s.index, rfl, fun j hj => ?_⟩
    have h : (F ⊗ Δ[1] : SSet.{u}).δ j s.top = (s.τ, cut s.k.castSucc) :=
      (congrArg Subtype.val hj).trans s.δ_top
    exact (s.face_index s.nonDegenerate h).elim And.left fun hlt => absurd hlt (lt_irrefl _)

/-- The last position over `0` as a weak rank function. -/
def rankFunction : (pairingCore A).WeakRankFunction ℕ where
  rank s := s.k
  lt {s t} h hd := by
    obtain ⟨hne, hlt⟩ := h
    obtain ⟨f, hf, hfx⟩ := SSet.N.le_iff_exists_mono.1 hlt.le
    obtain ⟨n, τ, k, h₁, h₂, h₃⟩ := s
    obtain ⟨n', τ', k', h₁', h₂', h₃'⟩ := t
    obtain rfl : n = n' := hd
    let f' : ⦋n⦌ ⟶ ⦋n + 1⦌ := f
    have : Mono f' := hf
    obtain ⟨j, hj⟩ := SimplexCategory.eq_δ_of_mono f'
    obtain rfl : f = SimplexCategory.δ j := hj
    let sx : Cell A := ⟨n, τ, k, h₁, h₂, h₃⟩
    let sy : Cell A := ⟨n, τ', k', h₁', h₂', h₃'⟩
    have e : (F ⊗ Δ[1] : SSet.{u}).δ j sy.top = (τ, cut k.castSucc) :=
      (congrArg Subtype.val hfx).trans sx.δ_top
    refine (sy.face_index h₁ e).resolve_left fun ⟨_, hτ, hk⟩ => hne ?_
    exact sx.eq_of_data rfl (heq_of_eq hτ) (congrArg (fun i : Fin n => (i : ℕ))
      (Fin.castSucc_injective _ hk))

instance : (pairingCore A).IsRegular :=
  (rankFunction A).isRegular

/-- The inclusion of the mapping cylinder in the cylinder is inner anodyne. -/
theorem innerAnodyneExtensions_cylinderBase :
    innerAnodyneExtensions (Subcomplex.homOfLE (cylinderBase_le A)) := by
  have h := (pairingCore A).pairing.innerAnodyneExtensions
  refine (innerAnodyneExtensions.arrow_mk_iso_iff ?_).1 h
  exact Arrow.isoMk
    { hom := Subcomplex.lift (Subfunctor.ι _ ≫ (cylinder A).ι) (by
        rintro m _ ⟨x, rfl⟩; exact x.2)
      inv := Subcomplex.lift (Subcomplex.homOfLE (cylinderBase_le A)) (by
        rintro m _ ⟨x, rfl⟩; exact x.2)
      hom_inv_id := rfl
      inv_hom_id := rfl } (Iso.refl _) rfl

end InfinityCat.RelativeLocalization
