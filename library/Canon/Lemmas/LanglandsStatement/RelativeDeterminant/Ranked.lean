import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Line
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.ConstantRank
import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Lattices

noncomputable section

universe u

open scoped TensorProduct ExteriorAlgebra

namespace LanglandsStatement.RelativeDet

open LanglandsStatement.RankedDet (IsStage Stage Relates wedgeRight)
open LanglandsSpectral

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J J' : Ideal A} {Γ : Submodule A (N₀ × N₁)}

theorem pow_smul_le {N : Type u} [AddCommGroup N] [Module A N] {a n : ℕ} (ha : J ^ a ≤ J')
    {L : Submodule A N} (h : J' ^ n • ⊤ ≤ L) : J ^ (a * n) • ⊤ ≤ L :=
  (Submodule.smul_mono_left (by rw [pow_mul]; exact Ideal.pow_right_mono ha n)).trans h

/-- A stage is a common lattice. -/
def ofStage (hJ : ∃ a, J ^ a ≤ J') (s : Stage R J' Γ) : CommonLattice R J Γ :=
  ⟨s.1.1, s.2.1, ⟨s.2.2.1.1, s.2.2.1.2.1, by
    obtain ⟨a, ha⟩ := hJ
    obtain ⟨n, hn, -⟩ := s.2.2.2.2
    exact ⟨_, pow_smul_le ha hn⟩⟩, ⟨s.2.2.2.1.1, s.2.2.2.1.2.1, by
    obtain ⟨a, ha⟩ := hJ
    obtain ⟨n, -, hn⟩ := s.2.2.2.2
    exact ⟨_, pow_smul_le ha hn⟩⟩⟩

variable (hJ : ∃ a, J ^ a ≤ J')

theorem determinant_left (s : Stage R J' Γ) :
    determinant R (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) =
      ⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) :=
  have := s.2.2.1.1
  have := s.2.2.1.2.1
  determinant_eq s.2.2.1.2.2

theorem determinant_right (s : Stage R J' Γ) :
    determinant R (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)) =
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)) :=
  have := s.2.2.2.1.1
  have := s.2.2.2.1.2.1
  determinant_eq s.2.2.2.1.2.2

/-- Maps of determinants at a stage are maps of top exterior powers. -/
def rankedValue (s : Stage R J' Γ) :
    (determinant R (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      determinant R (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁))) ≃ₗ[R]
    (⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁))) :=
  LinearEquiv.arrowCongr (LinearEquiv.ofEq _ _ (determinant_left s))
    (LinearEquiv.ofEq _ _ (determinant_right s))

theorem exists_ranked (ω : Family R J Γ) : ∃ ζ : LanglandsStatement.RankedDet.Family R J' Γ,
    ∀ s, ζ s = rankedValue s (ω (ofStage hJ s)) :=
  ⟨fun s => rankedValue s (ω (ofStage hJ s)), fun _ => rfl⟩

/-- The maps at the stages of one rank, which `ranked_apply` gives. -/
def ranked (ω : Family R J Γ) : LanglandsStatement.RankedDet.Family R J' Γ :=
  (exists_ranked hJ ω).choose

theorem ranked_apply (ω : Family R J Γ) (s : Stage R J' Γ) :
    ranked hJ ω s = rankedValue s (ω (ofStage hJ s)) :=
  (exists_ranked hJ ω).choose_spec s

theorem ranked_add (ω ω' : Family R J Γ) : ranked hJ (ω + ω') = ranked hJ ω + ranked hJ ω' :=
  funext fun s => by
    rw [Pi.add_apply, ranked_apply, ranked_apply, ranked_apply]
    exact map_add (rankedValue s) _ _

theorem ranked_smul (c : R) (ω : Family R J Γ) : ranked hJ (c • ω) = c • ranked hJ ω :=
  funext fun s => by
    rw [Pi.smul_apply, ranked_apply, ranked_apply]
    exact map_smul (rankedValue s) c _

theorem coe_map {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}
    (f : M →ₗ[R] N) (x : ⋀[R]^n M) :
    (exteriorPower.map n f x : ExteriorAlgebra R N) = ExteriorAlgebra.map f x := by
  induction (exteriorPower.ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_apply_coe,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.map_apply_ιMulti]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

theorem relates_ranked_iff {ω : Family R J Γ} {s : Stage R J' Γ} {x : ⋀[R]^s.1.2 N₀}
    {y : ⋀[R]^s.1.2 N₁} : Relates (ranked hJ ω) s x y ↔ Carries ω (ofStage hJ s) x y := by
  have hx : classOf (R := R) (ofStage hJ s).left x ∈ determinant R _ := by
    have := (exteriorPower.map s.1.2
      ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x).2
    rw [coe_map, ← determinant_left s] at this
    exact this
  rw [Relates, Subtype.ext_iff, coe_map]
  have e : (ranked hJ ω s (exteriorPower.map s.1.2
      ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x)).1 =
      (ω (ofStage hJ s) ⟨_, hx⟩).1 := by
    rw [ranked_apply]
    exact congrArg (fun z => (ω (ofStage hJ s) z).1) (Subtype.ext (coe_map _ x))
  rw [e]
  exact ⟨fun h => ⟨hx, h⟩, fun ⟨_, h⟩ => h⟩

variable (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)

include h₀ in
/-- The class of a product of as many pairs as the ranks for two lattices differ. -/
theorem classOf_ιMulti_mem {L L' : CommonLattice R J Γ} (h : L'.pairs ≤ L.pairs) {n m : ℕ}
    (hL : ∀ p, Module.rankAtStalk (R := R) (N₀ ⧸ L.left) p = n)
    (hL' : ∀ p, Module.rankAtStalk (R := R) (N₀ ⧸ L'.left) p = n + m) (w : Fin m → L.pairs) :
    classOf (R := R) (L'.pairs.submoduleOf L.pairs) (ExteriorAlgebra.ιMulti R m w) ∈
      determinant R (L.pairs ⧸ L'.pairs.submoduleOf L.pairs) := by
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := L'.2.2.1.1
  have := L'.2.2.1.2.1
  have hi := injective_subquotientMap (R := R) (f := LinearMap.fst A N₀ N₁) h₀ L.2.1 h
  obtain ⟨_, _⟩ := finite_projective_of_exact hi (exact_subquotientMap h)
    (surjective_quotientFactor _)
  have hr : ∀ p, Module.rankAtStalk (R := R) (L.pairs ⧸ L'.pairs.submoduleOf L.pairs) p = m :=
    fun p => by
    have h₁ := (kerRank (surjective_quotientFactor (R := R)
      (Submodule.map_mono (f := LinearMap.fst A N₀ N₁) h)) hL' hL).2 p
    rw [← h₁]
    exact congrFun (Module.rankAtStalk_eq_of_equiv ((LinearEquiv.ofInjective _ hi).trans
      (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.1 (exact_subquotientMap h)).symm))) p
  rw [determinant_eq hr, classOf, ExteriorAlgebra.map_apply_ιMulti]
  exact (exteriorPower.ιMulti R m _).2

include h₀ h₁ in
/-- What is carried for a lattice is carried for a smaller one after wedging with pairs. -/
theorem Carries.mul_ιMulti {ω : Family R J Γ} (hω : IsCompatible ω) {L L' : CommonLattice R J Γ}
    (h : L'.pairs ≤ L.pairs) {n m : ℕ} (hL : ∀ p, Module.rankAtStalk (R := R) (N₀ ⧸ L.left) p = n)
    (hL' : ∀ p, Module.rankAtStalk (R := R) (N₀ ⧸ L'.left) p = n + m) {x : ExteriorAlgebra R N₀}
    {y : ExteriorAlgebra R N₁} (hxy : Carries ω L x y) {w : Fin m → N₀ × N₁}
    (hw : ∀ i, w i ∈ L.pairs) : Carries ω L' (x * ExteriorAlgebra.ιMulti R m fun i => (w i).1)
      (y * ExteriorAlgebra.ιMulti R m fun i => (w i).2) := by
  have e {N : Type u} [AddCommGroup N] [Module R N] (f : N₀ × N₁ →ₗ[R] N) :
      ExteriorAlgebra.map (f ∘ₗ L.pairs.subtype.restrictScalars R)
        (ExteriorAlgebra.ιMulti R m fun i => ⟨w i, hw i⟩) =
          ExteriorAlgebra.ιMulti R m fun i => f (w i) := ExteriorAlgebra.map_apply_ιMulti _ _
  exact Eq.mp (congrArg₂ (fun a b => Carries ω L' (x * a) (y * b)) (e (.fst R N₀ N₁))
    (e (.snd R N₀ N₁))) (hxy.mul h₁ hω h (classOf_ιMulti_mem h₀ h hL hL' fun i => ⟨w i, hw i⟩))

include h₀ h₁ in
theorem isCompatible_ranked {ω : Family R J Γ} (hω : IsCompatible ω) :
    LanglandsStatement.RankedDet.IsCompatible (ranked hJ ω) := by
  intro s m K hK h w hw x
  obtain ⟨y, hy⟩ := exteriorPower.map_surjective
    (f := (s.1.1.map (LinearMap.snd A N₀ N₁)).mkQ.restrictScalars R)
    (Submodule.Quotient.mk_surjective _) (ranked hJ ω s (exteriorPower.map s.1.2
      ((s.1.1.map (LinearMap.fst A N₀ N₁)).mkQ.restrictScalars R) x))
  exact ⟨y, hy.symm, (relates_ranked_iff hJ).2 (((relates_ranked_iff hJ).1 hy.symm).mul_ιMulti
    h₀ h₁ hω (L := ofStage hJ s) (L' := ofStage hJ ⟨(K, s.1.2 + m), hK⟩) h
      s.2.2.1.2.2 hK.2.1.2.2 hw)⟩

/-- **The relative determinant by stages of one rank.** -/
def toRanked : relativeDetLine R J Γ →ₗ[R] LanglandsStatement.rankedDetLine R J' Γ where
  toFun ω := ⟨ranked hJ ω.1, isCompatible_ranked hJ h₀ h₁ ω.2⟩
  map_add' _ _ := Subtype.ext (ranked_add hJ _ _)
  map_smul' _ _ := Subtype.ext (ranked_smul hJ _ _)

variable (hdir : ∀ s t : Stage R J' Γ, ∃ u : Stage R J' Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
  (hcof : ∀ L : CommonLattice R J Γ, ∃ s : Stage R J' Γ, s.1.1 ≤ L.pairs)

include hJ hdir hcof in
/-- Lattices that hold stages are directed downwards when the stages are. -/
theorem exists_lattice_le (L M : CommonLattice R J Γ) :
    ∃ K : CommonLattice R J Γ, K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs := by
  obtain ⟨a, ha⟩ := hcof L
  obtain ⟨b, hb⟩ := hcof M
  obtain ⟨c, hca, hcb⟩ := hdir a b
  exact ⟨ofStage hJ c, hca.trans ha, hcb.trans hb⟩

include hdir hcof in
/-- A relative determinant whose lattices hold stages is the one by stages of one rank. -/
theorem bijective_toRanked (hne : Nonempty (Stage R J' Γ)) :
    Function.Bijective (toRanked (R := R) hJ h₀ h₁) := by
  obtain ⟨s⟩ := hne
  have e : atStage R J' Γ s ∘ toRanked (R := R) hJ h₀ h₁ =
    rankedValue s ∘ valueAt (J := J) (Γ := Γ) (ofStage hJ s) :=
    funext fun ω => ranked_apply hJ ω.1 s
  have h := (rankedValue s).bijective.comp
    (bijective_valueAt h₀ h₁ (exists_lattice_le hJ hdir hcof) (ofStage hJ s))
  rw [← e] at h
  exact (Function.Bijective.of_comp_iff' (bijective_atStage h₀ h₁ hdir s) _).1 h

include h₀ h₁ hdir hcof in
/-- Every compatible family at the stages of one rank comes from the relative determinant. -/
theorem exists_ranked_eq (hne : Nonempty (Stage R J' Γ))
    {ζ : LanglandsStatement.RankedDet.Family R J' Γ}
    (hζ : LanglandsStatement.RankedDet.IsCompatible ζ) :
    ∃ ω : relativeDetLine R J Γ, ranked hJ ω.1 = ζ :=
  ((bijective_toRanked hJ h₀ h₁ hdir hcof hne).2 ⟨ζ, hζ⟩).imp fun _ h => congrArg Subtype.val h

include h₀ h₁ hdir hcof in
/-- An element of the relative determinant is determined at the stages of one rank. -/
theorem eq_of_ranked_eq (hne : Nonempty (Stage R J' Γ)) {ω ω' : relativeDetLine R J Γ}
    (h : ranked hJ ω.1 = ranked hJ ω'.1) : ω = ω' :=
  (bijective_toRanked hJ h₀ h₁ hdir hcof hne).1 (Subtype.ext h)

end LanglandsStatement.RelativeDet
