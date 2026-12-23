/-
Scalars act faithfully on the empty surface over every ring with a square root of minus one.
-/
import Canon.Lemmas.ClarkMorrisonWalker.ClosedSpan
import Canon.Lemmas.ClarkMorrisonWalker.ClosedValue
import Canon.Lemmas.ClarkMorrisonWalker.FaithfulScalars
import Canon.Lemmas.Export.LinkHom.BaseChange

/-!
# Faithful scalars over every ring

Over the Gaussian integers at `ω = i` a closed surface is one multiple of the empty surface.  The
local relations over a ring with `ω ^ 2 = -1` are those over the Gaussian integers with their
coefficients changed, so the image of this multiple is an invariant there too, and no scalar but
zero kills the empty surface.

## Main results

* `ClarkMorrisonWalker.DisCob.smul_id_empty_eq_zero_iff_of_sq`.
-/

noncomputable section

namespace ClarkMorrisonWalker.DisCob

open CategoryTheory

/-- The multiple of the empty surface that a closed cobordism is over the Gaussian integers. -/
def gaussianValue (c : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty) :
    GaussianInt :=
  (exists_eq_smul_id (R := GaussianInt) (ω := gaussianI) (ofCobordism c)).choose

theorem ofCobordism_eq_gaussianValue
    (c : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty) :
    (ofCobordism c : (of _ : DisCob GaussianInt gaussianI) ⟶ of _) = gaussianValue c • 𝟙 _ :=
  (exists_eq_smul_id (R := GaussianInt) (ω := gaussianI) (ofCobordism c)).choose_spec

variable {R : Type} [CommRing R] {ω : Rˣ} (f : GaussianInt →+* R)

/-- The value of a combination of closed cobordisms over a ring with a square root of `-1`. -/
def ringValue :
    (Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty) →ₗ[R] R :=
  Finsupp.linearCombination R fun c => f (gaussianValue c)

theorem ringValue_single
    (c : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty) (r : R) :
    ringValue f (Finsupp.single c r) = r * f (gaussianValue c) :=
  Finsupp.linearCombination_single _ _ _

/-- Over the Gaussian integers the class of a combination is its value times the empty surface. -/
theorem map_eq_ringValue_smul
    (x : Free.of GaussianInt DisorientedSmoothing.empty ⟶ Free.of _ DisorientedSmoothing.empty) :
    (classFunctor GaussianInt gaussianI).map x =
      ringValue (.id GaussianInt) x • 𝟙 (of DisorientedSmoothing.empty) := by
  induction x using Finsupp.induction_linear with
  | zero =>
    exact ((classFunctor GaussianInt gaussianI).map_zero _ _).trans
      ((zero_smul _ _).symm.trans (congrArg (· • _) (map_zero (ringValue _)).symm))
  | add x y hx hy =>
    exact ((classFunctor GaussianInt gaussianI).map_add).trans ((congrArg₂ (· + ·) hx hy).trans
      ((add_smul _ _ _).symm.trans (congrArg (· • _) (map_add (ringValue _) x y).symm)))
  | single c r =>
    exact ((map_single (R := GaussianInt) (ω := gaussianI) c r).trans
      (congrArg (r • ·) (ofCobordism_eq_gaussianValue c))).trans
        ((smul_smul r _ _).trans (congrArg (· • _) (ringValue_single (.id GaussianInt) c r).symm))

/-- Over the Gaussian integers the value vanishes on what vanishes modulo the relations. -/
theorem ringValue_eq_zero_of_gaussian
    {z : Free.of GaussianInt DisorientedSmoothing.empty ⟶ Free.of _ DisorientedSmoothing.empty}
    (hz : z ∈ relationSpan (localRelations GaussianInt gaussianI) _ _) :
    ringValue (.id GaussianInt) z = 0 := by
  refine (smul_id_empty_eq_zero_iff _).1 ((map_eq_ringValue_smul z).symm.trans ?_)
  refine Eq.trans ?_ ((classFunctor GaussianInt gaussianI).map_zero _ _)
  exact (CategoryTheory.Quotient.functor_map_eq_iff (relationRel gaussianI) z 0).2
    (by rwa [relationRel, sub_zero])

/-- The value of two ends with a combination of pictures between them. -/
theorem ringValue_glueRelation {U M : DisorientedSmoothing}
    (q : DisorientedSurface M DisorientedSmoothing.empty →₀ R)
    (A : DisorientedCobordism DisorientedSmoothing.empty (U.disjointUnion M))
    (B : DisorientedCobordism U DisorientedSmoothing.empty) (c d : R) :
    ringValue f ((Finsupp.single A c : Free.of R _ ⟶ Free.of R _) ≫ glueRelation U ⟨M, q⟩ ≫
        (Finsupp.single B d : Free.of R _ ⟶ Free.of R _)) =
      c * d * q.sum fun P e => e * f (gaussianValue
        (A.comp ((DisorientedCobordism.mk (P.insertPicture U)).comp B))) := by
  unfold glueRelation
  induction q using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.mapDomain_zero, Finsupp.sum_zero_index, mul_zero]
    exact (congrArg (ringValue f) ((congrArg (_ ≫ ·) Limits.zero_comp).trans
      Limits.comp_zero)).trans (map_zero _)
  | add q q' hq hq' =>
    rw [Finsupp.mapDomain_add]
    erw [Preadditive.add_comp, Preadditive.comp_add]
    rw [map_add, hq, hq', Finsupp.sum_add_index' (by simp) (by simp [add_mul]), mul_add]
  | single P e =>
    rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (by simp)]
    refine (congrArg (ringValue f) (ClosedValue.single_comp_single₃ _ _ _ c e d)).trans ?_
    rw [ClosedValue.hom]
    refine (ringValue_single f _ _).trans ?_
    exact (fun v => by ring : ∀ v : R, c * (e * d) * v = c * d * (e * v)) _

variable {f}

/-- Every local relation is one over the Gaussian integers with its coefficients changed. -/
theorem exists_mapRange_eq (hf : f (gaussianI : GaussianInt) = ω) {r : LocalCombination R}
    (hr : r ∈ localRelations R ω) : ∃ r' ∈ localRelations GaussianInt gaussianI,
      r = ⟨r'.1, r'.2.mapRange f f.map_zero⟩ := by
  have hinv : f ((gaussianI⁻¹ : GaussianIntˣ) : GaussianInt) = ((ω⁻¹ : Rˣ) : R) := by
    have hu : Units.map f.toMonoidHom gaussianI = ω := Units.ext hf
    rw [← hu, ← map_inv]
    rfl
  simp only [localRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr ⊢
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, .inl rfl, by simp⟩
  · exact ⟨_, .inr (.inl rfl), by simp [Finsupp.mapRange_sub]⟩
  · exact ⟨_, .inr (.inr (.inl rfl)), by simp⟩
  · exact ⟨_, .inr (.inr (.inr (.inl rfl))), by simp [Finsupp.mapRange_sub]⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inl rfl)))), by simp [Finsupp.mapRange_sub, hf]⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inl rfl))))), by simp [Finsupp.mapRange_sub, hinv]⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),
      by simp [Finsupp.mapRange_sub, hinv]⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),
      by simp [Finsupp.mapRange_sub, hinv]⟩
  · exact ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))),
      by simp [Finsupp.mapRange_sub, hinv]⟩

/-- The value vanishes on what vanishes modulo the relations. -/
theorem ringValue_eq_zero (hf : f (gaussianI : GaussianInt) = ω)
    {z : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty}
    (hz : z ∈ relationSpan (localRelations R ω) _ _) : ringValue f z = 0 := by
  induction hz using Submodule.span_induction with
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]
  | mem z hz =>
    obtain ⟨r, hr, U, a, b, rfl⟩ := hz
    induction a using Finsupp.induction_linear with
    | zero => rw [Limits.zero_comp, map_zero]
    | add a a' ha ha' => rw [Preadditive.add_comp, map_add, ha, ha', add_zero]
    | single A c =>
      induction b using Finsupp.induction_linear with
      | zero => rw [Limits.comp_zero, Limits.comp_zero, map_zero]
      | add b b' hb hb' =>
        rw [Preadditive.comp_add, Preadditive.comp_add, map_add, hb, hb', add_zero]
      | single B d =>
        obtain ⟨⟨M, q⟩, hr', rfl⟩ := exists_mapRange_eq hf hr
        have h := (ringValue_glueRelation (.id GaussianInt) q A B 1 1).symm.trans
          (ringValue_eq_zero_of_gaussian (Submodule.subset_span
            ⟨⟨M, q⟩, hr', U, Finsupp.single A 1, Finsupp.single B 1, rfl⟩))
        rw [one_mul, one_mul] at h
        refine (ringValue_glueRelation f _ A B c d).trans (mul_eq_zero_of_right _ ?_)
        rw [Finsupp.sum_mapRange_index (by simp), ← map_zero f, ← h, map_finsuppSum]
        exact Finsupp.sum_congr fun P _ => (map_mul f _ _).symm

/-- **Scalars act faithfully on the empty surface** over every ring with `ω ^ 2 = -1`. -/
theorem smul_id_empty_eq_zero_iff_of_sq (hω : (ω : R) ^ 2 = -1) (c : R) :
    c • 𝟙 (of DisorientedSmoothing.empty : DisCob R ω) = 0 ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  obtain ⟨f, hf⟩ := Export.exists_ringHom_gaussianI ω hω
  let I : DisorientedCobordism DisorientedSmoothing.empty DisorientedSmoothing.empty :=
    DisorientedCobordism.mk (DisorientedSurface.product _)
  let s : Free.of R DisorientedSmoothing.empty ⟶ Free.of R DisorientedSmoothing.empty :=
    Finsupp.single I c
  have hs : (classFunctor R ω).map s = (classFunctor R ω).map 0 := by
    refine (map_single _ c).trans (Eq.trans ?_ ((classFunctor R ω).map_zero _ _).symm)
    exact (congrArg (c • ·) ofSurface_product).trans h
  have h₀ := ringValue_eq_zero hf
    ((CategoryTheory.Quotient.functor_map_eq_iff (relationRel ω) s 0).1 hs)
  have h₁ : gaussianValue I = 1 := by
    have := (ofCobordism_eq_gaussianValue I).symm.trans ofSurface_product
    rw [← sub_eq_zero, ← smul_id_empty_eq_zero_iff, sub_smul, this, one_smul, sub_self]
  rw [sub_zero, ringValue_single, h₁, map_one, mul_one] at h₀
  exact h₀

end ClarkMorrisonWalker.DisCob
