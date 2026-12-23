import Canon.Lemmas.IntegralTransform.Surface.Pieces
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Canon.Topology.Homotopy.Basic

/-!
# Families of pieces over extended simplices are homotopically constant

A simplex of the spaces of bordisms is a trivial family over its extended simplex. So its pieces
are products of a fibre with the extended simplex, and the map of pieces along a map of extended
simplices is a homotopy equivalence. Thus a simplex of a level of the bordism category gives a
diagram of spaces in which the directions of the simplex act by equivalences.

## Main results

* `IntegralTransform.Surface.exists_simplex_piece`: a piece is the total space of a simplex.
* `IntegralTransform.Surface.exists_homeomorph_prod`: such a total space is a product.
* `IntegralTransform.Surface.isHomotopyEquiv_pieceMap`: the maps of pieces along maps of extended
  simplices are homotopy equivalences.
-/

open HigherBord Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace IntegralTransform.Surface

variable {r n m d l l' : ℕ}

/-- The coordinates of a point of `ℝ^∞ × ℝ^d × |Δ^l|_e` below `r`. -/
def restrictInf (r : ℕ) (x : TotalInf d l) : Total r d l := (fun i => x.1 i, x.2)

/-- Taking the coordinates below `r` undoes extension by zero. -/
theorem restrictInf_toInf (x : Total r d l) : restrictInf r x.toInf = x := by
  refine Prod.ext (funext fun i => ?_) rfl
  simp [restrictInf, Total.toInf, extendZero]

/-- Extension by zero is continuous. -/
theorem continuous_toInf : Continuous (Total.toInf : Total r d l → TotalInf d l) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) continuous_snd
  by_cases h : i < r
  · simp only [extendZero, h, dif_pos]
    exact (continuous_apply (⟨i, h⟩ : Fin r)).comp continuous_fst
  · simpa [extendZero, h] using continuous_const

/-- Taking the coordinates below `r` is continuous. -/
theorem continuous_restrictInf : Continuous (restrictInf r : TotalInf d l → Total r d l) :=
  Continuous.prodMk
    (continuous_pi fun i : Fin r => (continuous_apply (i : ℕ)).comp
      (continuous_fst (X := ℕ → ℝ) (Y := (Fin d → ℝ) × ExtSimplex l))) continuous_snd

/-- The points of the total space of a family over a given parameter. -/
abbrev fibreAt (M : Set (Total r d l)) (s₀ : ExtSimplex l) :
    Set ((Fin r → ℝ) × (Fin d → ℝ)) :=
  {y | ((y.1, y.2, s₀) : Total r d l) ∈ M}

/-- The total space of a simplex is, over the extended simplex, the product of a fibre with
it. -/
theorem exists_homeomorph_prod {k : Fin d → ℕ} (ρ : PBordSimplex r n d k l) (s₀ : ExtSimplex l) :
    ∃ h : ↥(Total.toInf '' ρ.M) ≃ₜ fibreAt ρ.M s₀ × ExtSimplex l, ∀ x, (h x).2 = x.1.2.2 := by
  obtain ⟨Θ, Ψ, hΘ, hΨ, hinv, hΘd, hΨd⟩ := ρ.exists_trivialization s₀
  have hmem : ∀ x : ↥(Total.toInf '' ρ.M), restrictInf r x.1 ∈ ρ.M ∧
      (restrictInf r x.1).toInf = x.1 := by
    rintro ⟨_, y, hy, rfl⟩
    rw [restrictInf_toInf]
    exact ⟨hy, rfl⟩
  let a : ↥(Total.toInf '' ρ.M) → Ambient r d l := fun x => (restrictInf r x.1).toAmbient
  have ha : ∀ x, a x ∈ Total.toAmbient '' ρ.M := fun x => ⟨_, (hmem x).1, rfl⟩
  let b : fibreAt ρ.M s₀ × ExtSimplex l → Ambient r d l := fun q => (q.1.1.1, q.1.1.2, q.2.1)
  have hb : ∀ q, b q ∈ Total.toAmbient ''
      {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ ρ.M} :=
    fun q => ⟨(q.1.1.1, q.1.1.2, q.2), q.1.2, rfl⟩
  have hfib : ∀ x, ((Θ (a x)).1, (Θ (a x)).2.1) ∈ fibreAt ρ.M s₀ := fun x => by
    obtain ⟨y, hy, e⟩ := hΘ (ha x)
    rw [← e]
    exact hy
  have hback : ∀ q, ∃ y ∈ ρ.M, y.toAmbient = Ψ (b q) := fun q => hΨ (hb q)
  have hΨmem : ∀ q, ((((Ψ (b q)).1, (Ψ (b q)).2.1, q.2) : Total r d l)) ∈ ρ.M ∧
      Total.toAmbient (((Ψ (b q)).1, (Ψ (b q)).2.1, q.2) : Total r d l) = Ψ (b q) := fun q => by
    obtain ⟨y, hy, e⟩ := hback q
    have hs : y.2.2 = q.2 := Subtype.ext ((congrArg (fun z => z.2.2) e).trans (hΨd _ (hb q)).2)
    have ey : y = (((Ψ (b q)).1, (Ψ (b q)).2.1, q.2) : Total r d l) := by
      rw [← e, ← hs]
      rfl
    exact ey ▸ ⟨hy, e⟩
  have hac : Continuous a :=
    Total.continuous_toAmbient.comp (continuous_restrictInf.comp continuous_subtype_val)
  have hbc : Continuous b := by fun_prop
  have hΘc : Continuous fun x => Θ (a x) := continuous_iff_continuousAt.2 fun x =>
    ((hΘd _ (ha x)).1.continuousAt).comp hac.continuousAt
  have hΨc : Continuous fun q => Ψ (b q) := continuous_iff_continuousAt.2 fun q =>
    ((hΨd _ (hb q)).1.continuousAt).comp hbc.continuousAt
  refine ⟨
    { toFun := fun x => (⟨((Θ (a x)).1, (Θ (a x)).2.1), hfib x⟩, x.1.2.2)
      invFun := fun q => ⟨Total.toInf (((Ψ (b q)).1, (Ψ (b q)).2.1, q.2) : Total r d l),
        ⟨_, (hΨmem q).1, rfl⟩⟩
      left_inv := fun x => Subtype.ext ?_
      right_inv := fun q => ?_
      continuous_toFun := ((hΘc.fst.prodMk hΘc.snd.fst).subtype_mk _).prodMk
        (continuous_subtype_val.snd.snd)
      continuous_invFun := (continuous_toInf.comp
        (hΨc.fst.prodMk (hΨc.snd.fst.prodMk continuous_snd))).subtype_mk _ }, fun x => rfl⟩
  · dsimp only
    have e : b (⟨((Θ (a x)).1, (Θ (a x)).2.1), hfib x⟩, x.1.2.2) = Θ (a x) :=
      Prod.ext rfl (Prod.ext rfl (hΘd _ (ha x)).2.symm)
    rw [e, hinv.1 (ha x)]
    exact (hmem x).2
  · dsimp only
    have e : a ⟨Total.toInf (((Ψ (b q)).1, (Ψ (b q)).2.1, q.2) : Total r d l),
        ⟨_, (hΨmem q).1, rfl⟩⟩ = Ψ (b q) := by
      simp only [a, restrictInf_toInf]
      exact (hΨmem q).2
    simp only [e, hinv.2 (hb q)]
    rfl

/-- The segment between two points of an extended simplex. -/
def segmentTo (s₁ : ExtSimplex l) : C(I × ExtSimplex l, ExtSimplex l) :=
  ⟨fun q => ⟨(1 - (q.1 : ℝ)) • s₁.1 + (q.1 : ℝ) • q.2.1, by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, s₁.2, q.2.2]⟩, by fun_prop⟩

/-- Restriction of a trivial family along a map of extended simplices is a homotopy
equivalence. -/
theorem isHomotopyEquiv_restrict_of_prod {X : Set (TotalInf d l)} {F : Type*} [TopologicalSpace F]
    (h : ↥X ≃ₜ F × ExtSimplex l) (hh : ∀ x, (h x).2 = x.1.2.2)
    (f : Fin (l' + 1) → Fin (l + 1)) (φ : C(↥(TotalInf.map f ⁻¹' X), ↥X))
    (hφ : ∀ x, (φ x).1 = TotalInf.map f x.1) : φ.IsHomotopyEquiv := by
  let s₁ : ExtSimplex l' := ExtSimplex.vertex 0
  have hsymm : ∀ q, (h.symm q).1.2.2 = q.2 := fun q => by rw [← hh, h.apply_symm_apply]
  have hmem : ∀ (z : ↥X) (s : ExtSimplex l), z.1.2.2 = s →
      ((z.1.1, z.1.2.1, s) : TotalInf d l) ∈ X := by
    rintro z _ rfl
    exact z.2
  let g : C(↥X, ↥(TotalInf.map f ⁻¹' X)) :=
    ⟨fun x => ⟨((h.symm ((h x).1, ExtSimplex.map f s₁)).1.1,
        (h.symm ((h x).1, ExtSimplex.map f s₁)).1.2.1, s₁), by
      exact hmem _ _ (hsymm ((h x).1, ExtSimplex.map f s₁))⟩, by fun_prop⟩
  refine ⟨g, ⟨⟨⟨fun q => ⟨((h.symm ((h (φ q.2)).1,
      ExtSimplex.map f (segmentTo s₁ (q.1, q.2.1.2.2)))).1.1, (h.symm ((h (φ q.2)).1,
      ExtSimplex.map f (segmentTo s₁ (q.1, q.2.1.2.2)))).1.2.1,
      segmentTo s₁ (q.1, q.2.1.2.2)), ?_⟩, ?_⟩, fun x => ?_, fun x => ?_⟩⟩,
    ⟨⟨⟨fun q => h.symm ((h q.2).1, segmentTo (ExtSimplex.map f s₁) (q.1, q.2.1.2.2)), by fun_prop⟩,
      fun x => ?_, fun x => ?_⟩⟩⟩
  · exact hmem _ _ (hsymm ((h (φ q.2)).1, ExtSimplex.map f (segmentTo s₁ (q.1, q.2.1.2.2))))
  · have := ExtSimplex.continuous_map f
    fun_prop
  · have e : segmentTo s₁ (0, x.1.2.2) = s₁ := Subtype.ext (by simp [segmentTo])
    exact Subtype.ext (by simp [e, g])
  · have e : segmentTo s₁ (1, x.1.2.2) = x.1.2.2 := Subtype.ext (by simp [segmentTo])
    have e' : h.symm ((h (φ x)).1, ExtSimplex.map f x.1.2.2) = φ x := by
      refine h.symm_apply_eq.2 (Prod.ext rfl ?_)
      rw [hh, hφ]
      rfl
    refine Subtype.ext ?_
    simp only [e, e', hφ,
      ContinuousMap.id_apply]
    rfl
  · have e : segmentTo (ExtSimplex.map f s₁) (0, x.1.2.2) = ExtSimplex.map f s₁ :=
      Subtype.ext (by simp [segmentTo])
    refine Subtype.ext ?_
    simp only [e, ContinuousMap.comp_apply, hφ]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact hsymm ((h x).1, ExtSimplex.map f s₁)
  · have e : segmentTo (ExtSimplex.map f s₁) (1, x.1.2.2) = x.1.2.2 :=
      Subtype.ext (by simp [segmentTo])
    have e' : h.symm ((h x).1, x.1.2.2) = x := h.symm_apply_eq.2 (Prod.ext rfl (hh x).symm)
    simp [e, e']

variable {K : Fin 1 → ℕ}

/-- A piece is the total space of a simplex of a space of bordisms. -/
theorem exists_simplex_piece (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {i j : Fin (K 0 + 1)} (h : i ≤ j) :
    ∃ (r : ℕ) (ρ : PBordSimplex r n 1 (fun _ => 1) l), piece p S i j = Total.toInf '' ρ.M := by
  classical
  let γ : Fin (m + 1) → Fin (1 + 1) := Fin.cases 0 fun β => if β ∈ S then 1 else 0
  let g₀ : Fin (1 + 1) →o Fin (K 0 + 1) := ⟨![i, j], fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all⟩
  let g : ∀ a : Fin 1, Fin ((fun _ => 1) a + 1) →o Fin (K a + 1) := Fin.cases g₀ fun a => a.elim0
  obtain ⟨⟨r, hr⟩, -⟩ := ((p.gamma γ).reindex g).2
  obtain ⟨ρ, hI, hM⟩ := hr 0
  refine ⟨r, ρ, ?_⟩
  have hS : {β | ∃ c ∈ (univ : Set (Fin 1)), γ β.succ = c.succ} = S := by
    ext β
    by_cases hβ : β ∈ S <;> simp [γ, hβ]
  have hp : piece ((p.gamma γ).reindex g) univ 0 1 = piece p S i j := by
    rw [piece_reindex, piece_gamma, hS]
    rfl
  rw [← hp, hM]
  ext x
  simp only [piece, mem_inter_iff, mem_iUnion, mem_univ, exists_const, mem_preimage]
  refine ⟨fun ⟨⟨β, hx⟩, _⟩ => Subsingleton.elim β 0 ▸ hx, fun hx => ⟨⟨0, hx⟩, ?_⟩⟩
  obtain ⟨y, hy, rfl⟩ := hM ▸ hx
  have := ρ.subset_box y hy 0
  rw [hI] at this
  exact this

/-- **Pieces are homotopically constant in the simplex.** The map of pieces along a map of
extended simplices is a homotopy equivalence. -/
theorem isHomotopyEquiv_pieceMap (p : StablePBordTuple n 1 m K l) (S : Set (Fin m))
    {i j : Fin (K 0 + 1)} (h : i ≤ j) (f : Fin (l' + 1) → Fin (l + 1))
    (φ : C(↥(piece (p.spatial f) S i j), ↥(piece p S i j)))
    (hφ : ∀ x, (φ x).1 = TotalInf.map f x.1) : φ.IsHomotopyEquiv := by
  have general : ∀ {X : Set (TotalInf 1 l)} {Y : Set (TotalInf 1 l')} (_ : Y = TotalInf.map f ⁻¹' X)
      {r : ℕ} (ρ : PBordSimplex r n 1 (fun _ => 1) l) (_ : X = Total.toInf '' ρ.M)
      (φ : C(↥Y, ↥X)) (_ : ∀ x, (φ x).1 = TotalInf.map f x.1), φ.IsHomotopyEquiv := by
    rintro X Y rfl r ρ rfl φ hφ
    obtain ⟨e, he⟩ := exists_homeomorph_prod ρ (ExtSimplex.vertex 0)
    exact isHomotopyEquiv_restrict_of_prod e he f φ hφ
  obtain ⟨r, ρ, hρ⟩ := exists_simplex_piece p S h
  exact general (piece_spatial f p S i j) ρ hρ φ hφ

end IntegralTransform.Surface
