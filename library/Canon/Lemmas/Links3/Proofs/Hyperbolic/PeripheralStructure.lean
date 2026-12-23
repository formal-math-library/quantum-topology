import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Complete.CuspVector
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeEnds
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.Reflection.CuspedPattern
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Lemmas.Links3.Proofs.Hyperbolic.FutureNull
import Canon.Lemmas.Links3.Proofs.Hyperbolic.SphereAtInfinity
import Canon.Published3.Hyperbolic.BoundaryAction

/-!
# Marked ends and parabolic fixed points

The proofs about graphs of hyperbolic pieces give a lattice by a certificate, with a null vector for
each cusp, and mark the groups of the cusps by two model groups.  The null vectors belong to points
of the sphere at infinity, and the translations at a null vector are the parabolic isometries that
fix its point.  So the null vectors of the certificate represent the parabolic fixed points of the
lattice, and the markings represent the stabilisers of these points.

## Main results

* `Published3.Links.PeripheralStructure.boundaryAction_eq_iff`: the action on points at infinity and
  on null vectors.
* `Published3.Links.PeripheralStructure.isParabolic_iff`: parabolic isometries.
* `Published3.Links.PeripheralStructure.marks_iff`: marked ends and stabilisers.
-/

noncomputable section

open LowDimensionalTopology LowDimensionalTopology.GraphSystems
open Hyperbolic Hyperbolic.HalfSpaceModel Hyperbolic.HyperboloidCoord
open Published3.HyperboloidModel Matrix
open scoped MatrixGroups OnePoint

namespace Published3.Links.PeripheralStructure

/-- The coordinates of a vector of Minkowski space in the official model. -/
def coords : (ℝ × EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun z := Fin.cons z.1 z.2.ofLp
  map_add' z w := by
    ext i
    refine Fin.cases rfl (fun i => rfl) i
  map_smul' c z := by
    ext i
    refine Fin.cases rfl (fun i => rfl) i

/-- A point of the upper half-space has the same vector in both models. -/
theorem coords_hyperboloid (p : Hyperbolic.UpperHalfSpace) :
    coords (hyperboloid (upperHalfSpaceIsometryEquiv p)) = (ofHalfSpace p).1 := by
  have hn : ‖(upperHalfSpaceIsometryEquiv p).1‖ ^ 2 = Complex.normSq p.z + p.t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.normSq_apply, ← sq, ← sq]
    rfl
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · show time (coord _) = _
    rw [time_coord, hn]
    rfl
  · show coord (upperHalfSpaceIsometryEquiv p) i = _
    fin_cases i
    · rfl
    · rfl
    · show (‖(upperHalfSpaceIsometryEquiv p).1‖ ^ 2 - 1) / _ = _
      rw [hn]
      rfl

/-- A vector is determined by its coordinates. -/
theorem coords_injective : Function.Injective coords := fun _ _ h =>
  Prod.ext (congrFun h 0) (PiLp.ext fun i => congrFun h i.succ)

/-- The linear maps of an isometry agree. -/
theorem coords_linearRep (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (z : ℝ × EuclideanSpace ℝ (Fin 3)) :
    coords (linearRep (conjUpperHalfSpace f) z) = (lorentzAction f).1.1 *ᵥ coords z := by
  refine LinearMap.congr_fun (LinearMap.ext_on (span_range_hyperboloid (n := 2))
    (f := coords ∘ₗ (linearRep (conjUpperHalfSpace f)).toLinearMap)
    (g := mulVecLin (lorentzAction f).1.1 ∘ₗ coords) ?_) z
  rintro _ ⟨x, rfl⟩
  obtain ⟨p, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
  show coords (linearRep (conjUpperHalfSpace f) _) = _ *ᵥ coords _
  rw [linearRep_hyperboloid, conjUpperHalfSpace_apply, coords_hyperboloid, coords_hyperboloid,
    ← ofHalfSpace_isometryOfLorentz]
  exact congrArg (fun f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace =>
    (ofHalfSpace (f p)).1) (lorentzAction.symm_apply_apply f).symm

/-- The null vector of a point at infinity. -/
def nullVector (p : OnePoint ℂ) : ℝ × EuclideanSpace ℝ (Fin 3) :=
  (1, riemannSphere p)

/-- The null vector of a point at infinity is a future null vector. -/
theorem isFutureNull_nullVector (p : OnePoint ℂ) : IsFutureNull (nullVector p) :=
  (isFutureNull_iff_mem_lightCone _).2 (sphereVector (riemannSphere p)).2

/-- An isometry carries a point at infinity to another exactly when it carries the null vector of
the first to a vector orthogonal to that of the second. -/
theorem boundaryAction_eq_iff (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (p q : OnePoint ℂ) : boundaryAction f p = q ↔
      lorentzProd (linearRep (conjUpperHalfSpace f) (nullVector p)) (nullVector q) = 0 := by
  let w : lightCone 3 := ⟨(lorentzAction f).1.1 *ᵥ (sphereVector (riemannSphere p)).1,
    mulVec_mem_lightCone _ _⟩
  have hw : coords (linearRep (conjUpperHalfSpace f) (nullVector p)) = w.1 := coords_linearRep f _
  have h0 : boundaryAction f p = q ↔ spherePoint w = riemannSphere q :=
    riemannSphere.symm_apply_eq
  rw [h0]
  constructor
  · intro h
    have h1 := smul_sphereVector w
    rw [h, ← hw, ← show coords (nullVector q) = (sphereVector (riemannSphere q)).1 from rfl,
      ← map_smul] at h1
    rw [← coords_injective h1, map_smul, LinearMap.smul_apply, (isFutureNull_nullVector q).1,
      smul_zero]
  · intro h
    obtain ⟨a, -, ha⟩ := ((isFutureNull_nullVector p).map _).exists_smul_eq
      (isFutureNull_nullVector q) h
    have h1 : a • w.1 = (sphereVector (riemannSphere q)).1 := by
      rw [← hw, ← map_smul, ← ha]
      rfl
    refine (spherePoint_eq_of_smul_eq h1).trans ?_
    ext i
    simp [spherePoint, sphereVector]

/-- The isometry of a matrix acts at infinity by its Möbius transformation. -/
theorem boundaryAction_moebius (h : SL(2, ℂ)) (p : OnePoint ℂ) :
    boundaryAction (moebius h) p = moebiusAtInfinity h p :=
  (SphereAtInfinity.sphereMap_eq _ _).symm.trans
    (sphereMap_eq_of_tendsto (tendsto_smul_idealNhds h p))

/-- The null vector of the point at infinity. -/
theorem nullVector_infty : nullVector ∞ = infinityVector 2 := by
  refine Prod.ext rfl ?_
  ext i
  show (idealVector ∞).1 i.succ / (idealVector ∞).1 0 = _
  fin_cases i <;> simp [idealVector, infinityVector]

/-- The null vector of a point at infinity is the vector of a coordinate centred there. -/
theorem exists_cuspVector_eq (h : SL(2, ℂ)) : ∃ s : ℝ, 0 < s ∧
    cuspVector (conjUpperHalfSpace (moebius h)⁻¹) s =
      nullVector (moebiusAtInfinity h ∞) := by
  obtain ⟨s, hs, e⟩ := ((isFutureNull_nullVector ∞).map _).exists_smul_eq
    (isFutureNull_nullVector _) ((boundaryAction_eq_iff _ _ _).1 (boundaryAction_moebius h ∞))
  refine ⟨s, hs, ?_⟩
  rw [e, cuspVector, ← map_inv conjUpperHalfSpace, inv_inv, map_smul,
    nullVector_infty]

/-- A translation at a null vector is not changed by a multiple of this vector. -/
theorem translate_add_smul {d : ℕ} {n b : ℝ × EuclideanSpace ℝ (Fin (d + 1))}
    (hn : lorentzProd n n = 0) (hb : lorentzProd b n = 0) (r : ℝ)
    (z : ℝ × EuclideanSpace ℝ (Fin (d + 1))) :
    translate n (b + r • n) z = translate n b z := by
  simp only [translate, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hn, hb, lorentzProd_comm n b]
  module

/-- A translation at the vector of a chart is a horizontal translation in the chart. -/
theorem exists_similarity_of_isTranslation {d : ℕ} {a g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d}
    {s : ℝ} (hs : 0 < s) {b : ℝ × EuclideanSpace ℝ (Fin (d + 1))}
    (hb : lorentzProd b (cuspVector a s) = 0)
    (hg : IsTranslation (cuspVector a s) b g) :
    ∃ v, ∀ x, a (g x) = similarity 1 one_pos (.refl ℝ _) v (a x) := by
  set e := infinityVector d with he
  have hae : linearRep a (cuspVector a s) = s • e :=
    linearRep_apply_inv_apply a _
  obtain ⟨b', hb'⟩ : ∃ b', b' = linearRep a b := ⟨_, rfl⟩
  have h0 : lorentzProd b' (s • e) = 0 := by rw [← hae, hb', lorentzProd_linearRep, hb]
  have h1 : b'.1 = b'.2 (Fin.last d) := by
    rw [map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hs.ne', lorentzProd_apply] at h0
    simpa [he, infinityVector, EuclideanSpace.inner_single_right, sub_eq_zero] using h0
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i => b'.2 i.castSucc
  have h2 : b' = s⁻¹ • horizontalVector (s • u) + (b'.1 / s) • s • e := by
    refine Prod.ext ?_ ?_
    · simp [he, horizontalVector, infinityVector, div_mul_cancel₀ _ hs.ne']
    · ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [he, horizontalVector, infinityVector, div_mul_cancel₀ _ hs.ne', h1]
      · simp [he, horizontalVector, infinityVector, hs.ne', u, Fin.castSucc_ne_last]
  refine ⟨s • u, fun x => isModel_coord.injective
    (congrArg Prod.snd (?_ : hyperboloid _ = hyperboloid _))⟩
  rw [hyperboloid_similarity_one hs.ne', ← linearRep_hyperboloid a (g x),
    ← linearRep_hyperboloid g, hg, linearRep_translate, hae, ← hb', h2,
    translate_add_smul, linearRep_hyperboloid]
  · simp [he, isFutureNull_infinityVector.1]
  · simp [he, lorentzProd_horizontalVector_infinityVector]

/-- A horizontal translation in the two models. -/
theorem upperHalfSpaceIsometryEquiv_shift (w : ℂ) (q : Hyperbolic.UpperHalfSpace) :
    upperHalfSpaceIsometryEquiv (UpperHalfSpace.shift w q) =
      similarity 1 one_pos (.refl ℝ _) !₂[w.re, w.im] (upperHalfSpaceIsometryEquiv q) := by
  refine ext_horiz ?_ ?_
  · rw [horiz_similarity, one_smul]
    ext i
    fin_cases i <;> rfl
  · rw [height_similarity, one_mul]
    rfl

/-- An isometry is a translation in a coordinate exactly when it is one in the other model. -/
theorem forall_shift_iff (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (h : SL(2, ℂ)) (w : ℂ) : (∀ q, f (h • q) = h • UpperHalfSpace.shift w q) ↔
      ∀ x, conjUpperHalfSpace (moebius h)⁻¹ (conjUpperHalfSpace f x) =
        similarity 1 one_pos (.refl ℝ _) !₂[w.re, w.im]
          (conjUpperHalfSpace (moebius h)⁻¹ x) := by
  have ha (y : Hyperbolic.UpperHalfSpace) : conjUpperHalfSpace (moebius h)⁻¹
      (upperHalfSpaceIsometryEquiv (h • y)) = upperHalfSpaceIsometryEquiv y := by
    rw [conjUpperHalfSpace_apply]
    exact congrArg _ ((moebius h).symm_apply_apply y)
  constructor
  · intro H x
    obtain ⟨y, rfl⟩ := upperHalfSpaceIsometryEquiv.surjective x
    obtain ⟨q, rfl⟩ : ∃ q, h • q = y := ⟨h⁻¹ • y, smul_inv_smul h y⟩
    rw [conjUpperHalfSpace_apply, H, ha, ha, upperHalfSpaceIsometryEquiv_shift]
  · intro H q
    have h1 := H (upperHalfSpaceIsometryEquiv (h • q))
    rw [conjUpperHalfSpace_apply, ha, ← upperHalfSpaceIsometryEquiv_shift,
      conjUpperHalfSpace_apply] at h1
    exact (moebius h).symm_apply_eq.1 (upperHalfSpaceIsometryEquiv.injective h1)

/-- **Parabolic isometries.**  An isometry is that of a parabolic matrix that fixes the point `p` at
infinity exactly when it is a translation at the null vector of `p`, other than the identity. -/
theorem isParabolic_iff (f : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (p : OnePoint ℂ) :
    (∃ A : SL(2, ℂ), moebius A = f ∧ (A : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        moebiusAtInfinity A p = p) ↔
      f ≠ 1 ∧ ∃ b, lorentzProd b (nullVector p) = 0 ∧
        IsTranslation (nullVector p) b (conjUpperHalfSpace f) := by
  constructor
  · rintro ⟨A, rfl, hA, hp⟩
    obtain ⟨h, w, rfl, hw, hA⟩ := SiteCells.exists_eq_shift_of_isParabolic hA hp
    refine ⟨fun h1 => hw ?_, ?_⟩
    · have h2 := hA (.mk 0 1 one_pos)
      rw [h1] at h2
      have h3 := congrArg UpperHalfSpace.z (smul_left_cancel h h2)
      simpa [UpperHalfSpace.shift] using h3.symm
    · obtain ⟨s, hs, e⟩ := exists_cuspVector_eq h
      rw [← e]
      exact ⟨_, lorentzProd_translationVector_cuspVector _ _ _,
        isTranslation_cuspVector hs ((forall_shift_iff _ h w).1 hA)⟩
  · rintro ⟨hf, b, hb, hg⟩
    obtain ⟨h, rfl⟩ := exists_moebiusAtInfinity_infty_eq p
    obtain ⟨s, hs, e⟩ := exists_cuspVector_eq h
    rw [← e] at hb hg
    obtain ⟨v, hv⟩ := exists_similarity_of_isTranslation hs hb hg
    have hv' : v = !₂[(⟨v 0, v 1⟩ : ℂ).re, (⟨v 0, v 1⟩ : ℂ).im] := by
      ext i
      fin_cases i <;> rfl
    rw [hv'] at hv
    have h1 := eq_conj_translation ((forall_shift_iff f h ⟨v 0, v 1⟩).2 hv)
    rw [← moebius_translationMatrix, ← map_mul, ← map_inv, ← map_mul] at h1
    refine ⟨_, h1.symm, isParabolic_of_trace_sq ?_ (h1 ▸ hf), ?_⟩
    · have htr (B : SL(2, ℂ)) : (h * B * h⁻¹).1.trace = B.1.trace :=
        (trace_mul_comm (h * B).1 h⁻¹.1).trans
          (congrArg (fun C : SL(2, ℂ) => C.1.trace) (inv_mul_cancel_left h B))
      refine (congrArg (· ^ 2) (htr _)).trans ?_
      simp [translationMatrix, trace_fin_two]
      norm_num
    · rw [← moebiusAtInfinity_mul, inv_mul_cancel_right, moebiusAtInfinity_mul]
      exact congrArg _ (OnePoint.smul_infty_eq_self_iff.2 rfl)

/-- Every future null vector is a multiple of that of a point at infinity. -/
theorem exists_eq_smul_nullVector {n : ℝ × EuclideanSpace ℝ (Fin 3)} (hn : IsFutureNull n) :
    ∃ (p : OnePoint ℂ) (a : ℝ), 0 < a ∧ n = a • nullVector p := by
  let v : lightCone 3 := ⟨_, (isFutureNull_iff_mem_lightCone n).1 hn⟩
  refine ⟨riemannSphere.symm (spherePoint v), n.1, hn.2, coords_injective ?_⟩
  rw [map_smul, show coords (nullVector _) = (sphereVector (riemannSphere _)).1 from rfl,
    Homeomorph.apply_symm_apply]
  exact (smul_sphereVector v).symm

/-- A translation at a multiple of a null vector is a translation at this vector. -/
theorem isTranslation_of_smul {d : ℕ} {n b : ℝ × EuclideanSpace ℝ (Fin (d + 1))} {s : ℝ}
    {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d} (hg : IsTranslation (s • n) b g) :
    IsTranslation n (s • b) g := fun z => by
  rw [hg]
  simp only [translate, map_smul, LinearMap.smul_apply, smul_eq_mul]
  module

/-- A translation at a null vector that has finite order is the identity. -/
theorem eq_one_of_isTranslation {d : ℕ} {n b : ℝ × EuclideanSpace ℝ (Fin (d + 1))}
    (hn : IsFutureNull n) (hb : lorentzProd b n = 0) {g : HalfSpaceModel d ≃ᵢ HalfSpaceModel d}
    (hg : IsTranslation n b g) {m : ℕ} (hm : m ≠ 0) (h : g ^ m = 1) : g = 1 := by
  have h1 := hg.zpow hn.1 hb m
  rw [zpow_natCast, h] at h1
  refine IsometryEquiv.ext fun x => dist_eq_zero.1 (by_contra fun hx => ?_)
  have h2 := h1.cosh_dist x
  have h3 := Real.one_lt_cosh.2 hx
  rw [IsometryEquiv.coe_one, id_eq, dist_self, Real.cosh_zero] at h2
  have h4 : lorentzProd b b = 0 := by
    have hl := (hn.level_pos x).ne'
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
    have h5 : level x n ^ 2 * lorentzProd (((m : ℤ) : ℝ) • b) (((m : ℤ) : ℝ) • b) = 0 := by
      linarith
    simpa [hl, hm'] using h5
  rw [IsometryEquiv.coe_one, id_eq, hg.cosh_dist, h4] at h3
  simp at h3

section Certificate

variable {G J : Type*} [Group G] {D : LatticeData G J} {K : Subgroup G}
  {σ : G →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}

/-- **The cusps of a lattice with a certificate.**  The null vectors of the certificate belong to
points at infinity.  Their stabilisers are those of the certificate, they lie in different orbits,
and every parabolic fixed point of the lattice is in one of these orbits. -/
theorem exists_cuspPoints [Finite J] [K.Normal] [K.FiniteIndex]
    (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1) (h : D.IsCertificate (conjUpperHalfSpace.comp σ) K) :
    ∃ p : J → OnePoint ℂ,
      (∀ i j g, boundaryAction (σ g) (p j) = p i ↔ i = j ∧ g ∈ D.stab j) ∧
        ∀ q, IsParabolicFixedPoint σ.range q ↔ ∃ j g, boundaryAction (σ g) (p j) = q := by
  choose p a ha hp using fun j => exists_eq_smul_nullVector (h.isFutureNull j)
  refine ⟨p, fun i j g => ?_, fun q => ⟨?_, ?_⟩⟩
  · rw [boundaryAction_eq_iff]
    have h1 : lorentzProd (D.null i) (D.nullAt (conjUpperHalfSpace.comp σ) j g) = 0 ↔
        lorentzProd (linearRep (conjUpperHalfSpace (σ g)) (nullVector (p j))) (nullVector (p i)) =
          0 := by
      rw [lorentzProd_comm, LatticeData.nullAt, hp i, hp j]
      simp [(ha i).ne', (ha j).ne']
    rw [← h1]
    refine ⟨h.eq_of_orthogonal, ?_⟩
    rintro ⟨rfl, hg⟩
    rw [h.mem_stab_iff.1 hg]
    exact (h.isFutureNull i).1
  · rintro ⟨A, ⟨u, hu⟩, hA, hq⟩
    obtain ⟨hu1, b, hb, hg⟩ := (isParabolic_iff (σ u) q).1 ⟨A, hu.symm, hA, hq⟩
    obtain ⟨m, hm, -, hK⟩ := K.exists_pow_mem_of_index_ne_zero ‹K.FiniteIndex›.index_ne_zero u
    have hum : u ^ m ≠ 1 := fun e => hu1 <| (congrArg σ <| h.injective <|
      (eq_one_of_isTranslation (isFutureNull_nullVector q) hb hg hm.ne' (by
        rw [← map_pow, ← map_pow, e, map_one, map_one])).trans (map_one _).symm).trans (map_one σ)
    have htr := hg.zpow (isFutureNull_nullVector q).1 hb m
    rw [zpow_natCast, ← map_pow, ← map_pow] at htr
    obtain ⟨j, γ, hγ⟩ := h.exists_nullAt_orthogonal htf hK hum (isFutureNull_nullVector q) htr
    refine ⟨j, γ, (boundaryAction_eq_iff _ _ _).2 ?_⟩
    rw [LatticeData.nullAt, hp j] at hγ
    simpa [(ha j).ne'] using hγ
  · rintro ⟨j, g, rfl⟩
    set q := boundaryAction (σ g) (p j)
    have h1 : lorentzProd (nullVector q) (D.nullAt (conjUpperHalfSpace.comp σ) j g) = 0 := by
      have := (boundaryAction_eq_iff (σ g) (p j) q).1 rfl
      rw [lorentzProd_comm, LatticeData.nullAt, hp j]
      simp [this]
    obtain ⟨t, ht, e⟩ := (isFutureNull_nullVector q).exists_smul_eq (h.nullAt_isFutureNull j g) h1
    have h2 := (h.isTranslation_fst j).conj (conjUpperHalfSpace.comp σ g)
    rw [← map_inv, ← map_mul, ← map_mul,
      show linearRep _ (D.null j) = t • nullVector q from e] at h2
    have h3 : σ (g * D.fstGen j * g⁻¹) ≠ 1 := fun h3 => by
      have h5 : g * D.fstGen j * g⁻¹ = 1 := h.injective (by
        rw [MonoidHom.comp_apply, h3, map_one, map_one])
      rw [mul_inv_eq_one, mul_eq_left] at h5
      exact one_ne_zero (h.eq_zero_of_zpow_mul_eq_one (j := j) (k := 1) (l := 0) (by simp [h5])).1
    have h4 : lorentzProd (t • linearRep (conjUpperHalfSpace.comp σ g) (D.fstVec j))
        (nullVector q) = 0 := by
      rw [map_smul, LinearMap.smul_apply, ← map_smul, ← e, LatticeData.nullAt,
        lorentzProd_linearRep, h.fstVec_perp]
    obtain ⟨A, hA, hpar, hfix⟩ := (isParabolic_iff _ q).2 ⟨h3, _, h4, isTranslation_of_smul h2⟩
    exact ⟨A, ⟨_, hA.symm⟩, hpar, hfix⟩

/-- The model group of a marked end. -/
def Model : MarkedEnd G → Type
  | .inl _ => TorusEnd
  | .inr _ => AnnulusEnd

/-- The model groups are groups. -/
instance : ∀ m : MarkedEnd G, Group (Model m)
  | .inl _ => inferInstanceAs (Group TorusEnd)
  | .inr _ => inferInstanceAs (Group AnnulusEnd)

/-- A marked end as a homomorphism from its model group. -/
def marking : ∀ m : MarkedEnd G, Model m →* G
  | .inl m => m
  | .inr m => m

/-- The group of a marked end is the image of the marking. -/
theorem range_marking (m : MarkedEnd G) : (marking m).range = m.range := by
  cases m <;> rfl

/-- A marked end is injective if its marking is. -/
theorem injective_marking_iff (m : MarkedEnd G) : Function.Injective (marking m) ↔ m.Injective := by
  cases m <;> rfl

/-- **Marked ends and parabolic fixed points.**  A list of marked ends marks the cusps of a lattice
with a certificate exactly when the markings are injective, their images are conjugate to the
stabilisers of parabolic fixed points, and the stabiliser of each of these points is conjugate to
exactly one of the images. -/
theorem marks_iff [Finite J] [K.Normal] [K.FiniteIndex] (htf : ∀ g ∈ K, IsOfFinOrder g → g = 1)
    (h : D.IsCertificate (conjUpperHalfSpace.comp σ) K) {ends : List ℕ} {m : ℕ → MarkedEnd G} :
    D.Marks ends m ↔ (∀ e ∈ ends, (m e).Injective) ∧
      (∀ e ∈ ends, ∃ p, IsParabolicFixedPoint σ.range p ∧
        ∃ g, ∀ z, g * z * g⁻¹ ∈ (m e).range ↔ boundaryAction (σ z) p = p) ∧
      ∀ p, IsParabolicFixedPoint σ.range p → ∃! e, e ∈ ends ∧
        ∃ g, ∀ z, g * z * g⁻¹ ∈ (m e).range ↔ boundaryAction (σ z) p = p := by
  obtain ⟨p, hp, hpar⟩ := exists_cuspPoints htf h
  have hst (j : J) (x z : G) : boundaryAction (σ z) (boundaryAction (σ x) (p j)) =
      boundaryAction (σ x) (p j) ↔ x⁻¹ * z * x ∈ D.stab j := by
    have h1 := hp j j (x⁻¹ * z * x)
    simp only [map_mul, map_inv, Homeomorph.mul_apply, true_and] at h1
    exact (boundaryAction (σ x)).symm_apply_eq.symm.trans h1
  constructor
  · intro hM
    refine ⟨hM.injective, fun e he => ?_, fun q hq => ?_⟩
    · obtain ⟨j, x, hx⟩ := hM.exists_cusp e he
      refine ⟨_, (hpar _).2 ⟨j, x, rfl⟩, 1, fun z => ?_⟩
      rw [one_mul, inv_one, mul_one, hx, hst]
    · obtain ⟨j, g, rfl⟩ := (hpar q).1 hq
      obtain ⟨e, he, x, hx⟩ := hM.surj j
      refine ⟨e, ⟨he, x * g⁻¹, fun z => ?_⟩, fun e' ⟨he', y, hy⟩ => ?_⟩
      · rw [hx, hst]
        group
      · refine hM.inj e' he' e he (y * g * x⁻¹) fun z => ?_
        have h1 := (hy (y⁻¹ * z * y)).trans (hst j g _)
        rw [show y * (y⁻¹ * z * y) * y⁻¹ = z by group] at h1
        rw [h1, hx]
        group
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun e he => ?_, fun e he e' he' x hx => ?_, fun j => ?_⟩
    · obtain ⟨q, hq, y, hy⟩ := h2 e he
      obtain ⟨j, g, rfl⟩ := (hpar q).1 hq
      refine ⟨j, y * g, fun z => ?_⟩
      have h4 := (hy (y⁻¹ * z * y)).trans (hst j g _)
      rw [show y * (y⁻¹ * z * y) * y⁻¹ = z by group] at h4
      rw [h4]
      group
    · obtain ⟨q, hq, y, hy⟩ := h2 e he
      refine (h3 q hq).unique ⟨he, y, hy⟩ ⟨he', x⁻¹ * y, fun z => ?_⟩
      rw [← hy, hx]
      group
    · obtain ⟨e, ⟨he, y, hy⟩, -⟩ := h3 (p j) ((hpar _).2 ⟨j, 1, by simp⟩)
      refine ⟨e, he, y, fun z => ?_⟩
      have h4 := (hy (y⁻¹ * z * y)).trans (hp j j _)
      rwa [show y * (y⁻¹ * z * y) * y⁻¹ = z by group, and_iff_right rfl] at h4

end Certificate

end Published3.Links.PeripheralStructure
