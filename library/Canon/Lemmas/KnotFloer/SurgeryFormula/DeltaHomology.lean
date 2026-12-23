/-
The homology of the kernel of a power of the variable in a graded complex over `F₂[U]`.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Canon.Lemmas.HeegaardFloer.HomogeneousClasses
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedModules
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereTower

/-!
# The complexes `CF^δ`

In a graded complex over `F₂[U]` with `U` onto, the kernel of `U ^ n` is a subcomplex.  Its
homology is that of the whole complex in degrees less than `2 n - 1` above the lowest class, and a
chain map that is bijective on the homology of the whole complexes is bijective on that of the
kernels, by the five lemma for `U ^ n`.

## Main definitions

* `SurgeryFormula.deltaPiece`: the pieces of the homology of the kernel of `U ^ n`.

## Main results

* `SurgeryFormula.bijOn_deltaPiece`: the low pieces agree with those of the whole complex.
* `SurgeryFormula.delta_quasiIso`: the five lemma.
* `SurgeryFormula.hasRelativelyGradedEquiv_deltaPiece`: graded isomorphisms from chain maps.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

variable {B B' : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' : Module.End (ZMod 2) (B' →₀ ZMod 2)} {gr : B → ℤ} {gr' : B' → ℤ}

/-- A complex over `F₂[U]` on a graded basis in which `U` is onto, as the complexes of the
flavour `+`. -/
structure IsPlusComplex (U δ : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ) : Prop where
  /-- The variable commutes with the differential. -/
  commute : Commute U δ
  /-- The differential squares to zero. -/
  sq_zero : ∀ v, δ (δ v) = 0
  /-- The variable is onto. -/
  surjective : Function.Surjective U
  /-- The differential has degree `-1`. -/
  differential_homogeneous : IsHomogeneous gr gr (-1) δ
  /-- The variable has degree `-2`. -/
  U_homogeneous : IsHomogeneous gr gr (-2) U

/-- The part of a degree lies in that degree. -/
theorem filter_mem_degree (v : B →₀ ZMod 2) (k : ℤ) :
    v.filter (gr · = k) ∈ supported (ZMod 2) (ZMod 2) {b | gr b = k} :=
  filter_mem_supported v k

/-- A combination of one degree is its part of that degree. -/
theorem filter_eq_of_mem_supported {v : B →₀ ZMod 2} {k : ℤ}
    (hv : v ∈ supported (ZMod 2) (ZMod 2) {b | gr b = k}) : v.filter (gr · = k) = v :=
  (filter_eq_self_iff _ _).2 fun _ hb => (mem_supported _ _).1 hv (mem_support_iff.2 hb)

/-- A combination is the sum of its parts of the degrees in its support. -/
theorem sum_filter_degree (v : B →₀ ZMod 2) :
    ∑ i ∈ v.support.image gr, v.filter (gr · = i) = v := by
  ext b
  rw [finsetSum_apply]
  simp only [Finsupp.filter_apply, Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 fun hb => h (Finset.mem_image_of_mem gr hb)).symm

/-- A homogeneous combination in the image of a homogeneous map is the image of a homogeneous
one. -/
theorem exists_homogeneous_preimage {c : ℤ} {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hf : IsHomogeneous gr gr' c f) {v : B' →₀ ZMod 2} {e k : ℤ}
    (hv : v ∈ supported (ZMod 2) (ZMod 2) {b | gr' b = k}) (hek : e + c = k)
    (h : v ∈ LinearMap.range f) :
    ∃ u ∈ supported (ZMod 2) (ZMod 2) {b | gr b = e}, f u = v := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨w.filter (gr · = e), filter_mem_degree w e, by
    rw [← filter_apply hf, hek, filter_eq_of_mem_supported hv]⟩

/-- A power of the variable has degree minus twice the exponent. -/
theorem isHomogeneous_pow (hU : IsHomogeneous gr gr (-2) U) (n : ℕ) :
    IsHomogeneous gr gr (-(2 * n : ℤ)) (U ^ n) := by
  induction n with
  | zero => simpa [Module.End.one_eq_id] using isHomogeneous_id (gr := gr)
  | succ m ih =>
    rw [pow_succ', Module.End.mul_eq_comp]
    exact IsHomogeneous.comp' hU ih (by push_cast; ring)

/-- Powers of the variable commute with the differential. -/
theorem IsPlusComplex.pow_comm (P : IsPlusComplex U δ gr) (n : ℕ) (v : B →₀ ZMod 2) :
    (U ^ n) (δ v) = δ ((U ^ n) v) :=
  LinearMap.congr_fun (P.commute.pow_left n).eq v

/-- Powers of the variable are onto. -/
theorem IsPlusComplex.pow_surjective (P : IsPlusComplex U δ gr) (n : ℕ) :
    Function.Surjective (U ^ n : Module.End (ZMod 2) (B →₀ ZMod 2)) := by
  rw [Module.End.coe_pow]
  exact P.surjective.iterate n

variable (U) in
/-- The variable on the kernel of `U ^ n`. -/
def deltaU (n : ℕ) : Module.End (ZMod 2) ↥(LinearMap.ker (U ^ n)) :=
  U.restrict fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hv, map_zero]

/-- The differential on the kernel of `U ^ n`. -/
def deltaD (h : Commute U δ) (n : ℕ) : Module.End (ZMod 2) ↥(LinearMap.ker (U ^ n)) :=
  δ.restrict fun v hv => by
    rw [LinearMap.mem_ker] at hv ⊢
    rw [← Module.End.mul_apply, (h.pow_left n).eq, Module.End.mul_apply, hv, map_zero]

/-- The value of the restricted variable. -/
theorem coe_deltaU (n : ℕ) (v : LinearMap.ker (U ^ n)) :
    (deltaU U n v : B →₀ ZMod 2) = U v :=
  rfl

/-- The value of the restricted differential. -/
theorem coe_deltaD (h : Commute U δ) (n : ℕ) (v : LinearMap.ker (U ^ n)) :
    (deltaD h n v : B →₀ ZMod 2) = δ v :=
  rfl

/-- The restricted maps commute. -/
theorem commute_delta (h : Commute U δ) (n : ℕ) : Commute (deltaU U n) (deltaD h n) :=
  LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun h.eq v.1)

/-- The homology of the kernel of `U ^ n`, over the polynomials. -/
abbrev deltaHomology (h : Commute U δ) (n : ℕ) : ModuleCat (ZMod 2)[X] :=
  polynomialHomology (deltaU U n) (deltaD h n)

/-- The classes of degree `k` in the homology of the kernel of `U ^ n`. -/
def deltaPiece (h : Commute U δ) (gr : B → ℤ) (n : ℕ) (k : ℤ) :
    AddSubgroup (deltaHomology h n) where
  carrier := {x | ∃ (v : LinearMap.ker (U ^ n)) (hv : deltaD h n v = 0),
    (v : B →₀ ZMod 2) ∈ supported (ZMod 2) (ZMod 2) {b | gr b = k} ∧
      cycleClass (commute_delta h n) v hv = x}
  zero_mem' := ⟨0, map_zero _, zero_mem _, (cycleClass_eq_zero _).2 (zero_mem _)⟩
  add_mem' := by
    rintro _ _ ⟨v, hv, hs, rfl⟩ ⟨w, hw, ht, rfl⟩
    exact ⟨v + w, by rw [map_add, hv, hw, add_zero], add_mem hs ht,
      FloerAnalysis.PolynomialHomology.cycleClass_add _ _ _ hv hw⟩
  neg_mem' := by
    rintro _ ⟨v, hv, hs, rfl⟩
    refine ⟨-v, Subtype.ext ?_, neg_mem hs, rfl⟩
    change δ (-v.1) = 0
    rw [map_neg, show δ v.1 = 0 from congrArg Subtype.val hv, neg_zero]

/-- The variable lowers the degree by two on the homology of the kernel. -/
theorem X_smul_mem_deltaPiece (P : IsPlusComplex U δ gr) {n : ℕ} {k : ℤ}
    {x : deltaHomology P.commute n} (hx : x ∈ deltaPiece P.commute gr n k) :
    (Polynomial.X : (ZMod 2)[X]) • x ∈ deltaPiece P.commute gr n (k - 2) := by
  obtain ⟨v, hv, hs, rfl⟩ := hx
  refine ⟨deltaU U n v, ?_, ?_,
    (FloerAnalysis.PolynomialHomology.X_smul_cycleClass _ v hv).symm⟩
  · rw [← Module.End.mul_apply, ← (commute_delta P.commute n).eq, Module.End.mul_apply, hv,
      map_zero]
  · rw [coe_deltaU, sub_eq_add_neg]
    exact apply_mem_supported P.U_homogeneous hs

/-- The variable lowers the degree by two on the homology. -/
theorem X_smul_mem_piece (P : IsPlusComplex U δ gr) {k : ℤ} {x : polynomialHomology U δ}
    (hx : x ∈ homologyPiece U δ gr k) :
    (Polynomial.X : (ZMod 2)[X]) • x ∈ homologyPiece U δ gr (k - 2) := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece P.commute hx
  rw [FloerAnalysis.PolynomialHomology.X_smul_cycleClass]
  exact cycleClass_mem_piece P.commute (sub_eq_add_neg k 2 ▸ apply_mem_supported P.U_homogeneous hs)

/-- The inclusion of the kernel induces a linear map of homologies. -/
theorem exists_deltaInclusion (P : IsPlusComplex U δ gr) (n : ℕ) :
    ∃ j : deltaHomology P.commute n →ₗ[(ZMod 2)[X]] polynomialHomology U δ,
      ∀ v hv, j (cycleClass (commute_delta P.commute n) v hv) =
        cycleClass P.commute v.1 (by
          rw [← coe_deltaD P.commute n v, hv]
          rfl) :=
  FloerAnalysis.PolynomialHomology.exists_map (commute_delta P.commute n) P.commute
    (LinearMap.ker (U ^ n)).subtype (fun v hv => congrArg Subtype.val hv)
    (fun v => ⟨v.1, rfl⟩) fun v _ => by
      rw [Submodule.subtype_apply, Submodule.subtype_apply, coe_deltaU, sub_self]
      exact zero_mem _

/-- **The low pieces.**  When there is no class below degree `m`, the pieces of the kernel of
`U ^ n` of degree `k` with `k + 1 - 2 n < m` are those of the whole complex. -/
theorem bijOn_deltaPiece (P : IsPlusComplex U δ gr) {n : ℕ}
    (j : deltaHomology P.commute n →ₗ[(ZMod 2)[X]] polynomialHomology U δ)
    (hj : ∀ v hv, j (cycleClass (commute_delta P.commute n) v hv) =
      cycleClass P.commute v.1 (by
          rw [← coe_deltaD P.commute n v, hv]
          rfl))
    {m : ℤ} (hm : ∀ i < m, homologyPiece U δ gr i = ⊥) {k : ℤ} (hk : k + 1 - 2 * n < m) :
    Set.BijOn j (deltaPiece P.commute gr n k : Set _) (homologyPiece U δ gr k : Set _) := by
  have low : ∀ i < m, ∀ w ∈ supported (ZMod 2) (ZMod 2) {b | gr b = i}, δ w = 0 →
      ∃ u ∈ supported (ZMod 2) (ZMod 2) {b | gr b = i + 1}, δ u = w := by
    intro i hi w hw hdw
    have h0 : cycleClass P.commute w hdw = 0 := by
      have := cycleClass_mem_piece P.commute (hv := hdw) hw
      rwa [hm i hi, AddSubgroup.mem_bot] at this
    exact exists_homogeneous_preimage P.differential_homogeneous hw (by ring)
      ((cycleClass_eq_zero P.commute).1 h0)
  have hUn := isHomogeneous_pow P.U_homogeneous n
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, hs, rfl⟩
    rw [hj]
    exact cycleClass_mem_piece P.commute hs
  · intro x hx y hy hxy
    rw [← sub_eq_zero]
    obtain ⟨v, hv, hs, hvx⟩ := sub_mem hx hy
    rw [← hvx]
    have h0 : j (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    rw [← hvx, hj, cycleClass_eq_zero] at h0
    obtain ⟨w, hw, hdw⟩ :=
      exists_homogeneous_preimage (e := k + 1) P.differential_homogeneous hs (by ring) h0
    obtain ⟨u, hu, hdu⟩ := low (k + 1 - 2 * n) hk ((U ^ n) w)
      (by rw [sub_eq_add_neg]; exact apply_mem_supported hUn hw)
      (by rw [← P.pow_comm, hdw]; exact v.2)
    obtain ⟨u', -, rfl⟩ := exists_homogeneous_preimage (e := k + 2) hUn hu (by ring)
      (P.pow_surjective n u)
    refine (cycleClass_eq_zero _).2 ⟨⟨w - δ u', ?_⟩, Subtype.ext ?_⟩
    · rw [LinearMap.mem_ker, map_sub, P.pow_comm, hdu, sub_self]
    · rw [coe_deltaD, map_sub, P.sq_zero, sub_zero]
      exact hdw
  · intro x hx
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece P.commute hx
    obtain ⟨u, hu, hdu⟩ := low (k - 2 * n) (by omega) ((U ^ n) v)
      (by rw [sub_eq_add_neg]; exact apply_mem_supported hUn hs)
      (by rw [← P.pow_comm, hv, map_zero])
    obtain ⟨u', hu', rfl⟩ := exists_homogeneous_preimage (e := k + 1) hUn hu (by ring)
      (P.pow_surjective n u)
    have hmem : v - δ u' ∈ LinearMap.ker (U ^ n) := by
      rw [LinearMap.mem_ker, map_sub, P.pow_comm, hdu, sub_self]
    have hcyc : deltaD P.commute n ⟨v - δ u', hmem⟩ = 0 := by
      apply Subtype.ext
      rw [coe_deltaD, map_sub, hv, P.sq_zero, sub_zero]
      rfl
    refine ⟨cycleClass _ ⟨v - δ u', hmem⟩ hcyc, ⟨_, hcyc, sub_mem hs ?_, rfl⟩, ?_⟩
    · have := apply_mem_supported P.differential_homogeneous hu'
      simpa using this
    · rw [hj]
      exact cycleClass_eq P.commute ⟨-u', by
        change δ (-u') = v - δ u' - v
        rw [map_neg]; abel⟩

/-- **The five lemma.**  A chain map commuting with `U` that is bijective on the homology of the
whole complexes is bijective on that of the kernels of `U ^ n`. -/
theorem delta_quasiIso (P : IsPlusComplex U δ gr) (P' : IsPlusComplex U' δ' gr')
    (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (hfd : ∀ v, f (δ v) = δ' (f v))
    (hfU : ∀ v, f (U v) = U' (f v))
    (hinj : ∀ v, δ v = 0 → f v ∈ LinearMap.range δ' → v ∈ LinearMap.range δ)
    (hsurj : ∀ w, δ' w = 0 → ∃ v, δ v = 0 ∧ f v - w ∈ LinearMap.range δ') (n : ℕ) :
    (∀ v, (U ^ n) v = 0 → δ v = 0 → (∃ u, (U' ^ n) u = 0 ∧ δ' u = f v) →
        ∃ w, (U ^ n) w = 0 ∧ δ w = v) ∧
      ∀ w, (U' ^ n) w = 0 → δ' w = 0 →
        ∃ v, (U ^ n) v = 0 ∧ δ v = 0 ∧ ∃ u, (U' ^ n) u = 0 ∧ δ' u = f v - w := by
  have hfn : ∀ v, f ((U ^ n) v) = (U' ^ n) (f v) := by
    intro v
    induction n generalizing v with
    | zero => rfl
    | succ m ih => rw [pow_succ, Module.End.mul_apply, ih, hfU, pow_succ, Module.End.mul_apply]
  constructor
  · rintro v hv hdv ⟨u, hu, hdu⟩
    obtain ⟨w, hw⟩ := hinj v hdv ⟨u, hdu⟩
    obtain ⟨z, hz, e, he⟩ := hsurj (f w - u) (by rw [map_sub, ← hfd, hw, hdu, sub_self])
    obtain ⟨p, hp⟩ := hinj ((U ^ n) (w - z))
      (by rw [← P.pow_comm, map_sub, hz, hw, sub_zero, hv]) ⟨-(U' ^ n) e, by
        rw [map_neg, ← P'.pow_comm, he, hfn]
        simp only [map_sub, hu]
        abel⟩
    obtain ⟨p', rfl⟩ := P.pow_surjective n p
    refine ⟨w - z - δ p', ?_, ?_⟩
    · rw [map_sub, P.pow_comm, hp, sub_self]
    · rw [map_sub, map_sub, hz, hw, P.sq_zero, sub_zero, sub_zero]
  · intro w hw hdw
    obtain ⟨z, hz, e, he⟩ := hsurj w hdw
    obtain ⟨p, hp⟩ := hinj ((U ^ n) z) (by rw [← P.pow_comm, hz, map_zero]) ⟨(U' ^ n) e, by
      rw [← P'.pow_comm, he, map_sub, hw, sub_zero, hfn]⟩
    obtain ⟨p', rfl⟩ := P.pow_surjective n p
    obtain ⟨q, hq, r, hr⟩ := hsurj ((U' ^ n) (e - f p')) (by
      rw [← P'.pow_comm, map_sub, he, ← hfd, map_sub, map_sub, hw, ← hfn, ← hfn, P.pow_comm, hp]
      abel)
    obtain ⟨q', rfl⟩ := P.pow_surjective n q
    obtain ⟨r', rfl⟩ := P'.pow_surjective n r
    refine ⟨z - δ p' - δ q', ?_, ?_, e - f p' - f q' + δ' r', ?_, ?_⟩
    · rw [map_sub, map_sub, P.pow_comm, P.pow_comm, hp, hq]
      abel
    · rw [map_sub, map_sub, hz, P.sq_zero, P.sq_zero, sub_zero, sub_zero]
    · rw [map_add, map_sub, P'.pow_comm, hr, hfn]
      abel
    · simp only [map_add, map_sub, he, hfd, P'.sq_zero]
      abel

/-- **Graded isomorphisms of the homologies of the kernels.**  A map that on the kernel of `U ^ n`
commutes with the differentials and the variables, is homogeneous of degree `c` and is bijective
on homology keeps the pieces. -/
theorem hasRelativelyGradedEquiv_deltaPiece (P : IsPlusComplex U δ gr)
    (P' : IsPlusComplex U' δ' gr') (n : ℕ) (c : ℤ)
    (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2))
    (hmem : ∀ v, (U ^ n) v = 0 → (U' ^ n) (f v) = 0)
    (hfd : ∀ v, (U ^ n) v = 0 → f (δ v) = δ' (f v))
    (hfU : ∀ v, (U ^ n) v = 0 → f (U v) = U' (f v))
    (hf : ∀ k v, (U ^ n) v = 0 → v ∈ supported (ZMod 2) (ZMod 2) {b | gr b = k} →
      f v ∈ supported (ZMod 2) (ZMod 2) {b | gr' b = k + c})
    (hinj : ∀ v, (U ^ n) v = 0 → δ v = 0 → (∃ u, (U' ^ n) u = 0 ∧ δ' u = f v) →
      ∃ w, (U ^ n) w = 0 ∧ δ w = v)
    (hsurj : ∀ w, (U' ^ n) w = 0 → δ' w = 0 →
      ∃ v, (U ^ n) v = 0 ∧ δ v = 0 ∧ ∃ u, (U' ^ n) u = 0 ∧ δ' u = f v - w) :
    HasRelativelyGradedEquiv (R := ZMod 2) (deltaPiece P.commute gr n)
      (deltaPiece P'.commute gr' n) := by
  let g : LinearMap.ker (U ^ n) →ₗ[ZMod 2] LinearMap.ker (U' ^ n) :=
    f.restrict fun v hv => hmem v hv
  have hgd : ∀ v, g (deltaD P.commute n v) = deltaD P'.commute n (g v) :=
    fun v => Subtype.ext (hfd v.1 v.2)
  obtain ⟨Φ, hΦ⟩ := FloerAnalysis.PolynomialHomology.exists_map (commute_delta P.commute n)
    (commute_delta P'.commute n) g (fun v hv => by rw [← hgd, hv, map_zero])
    (fun v => ⟨g v, (hgd v).symm⟩) fun v _ => by
      rw [show g (deltaU U n v) = deltaU U' n (g v) from Subtype.ext (hfU v.1 v.2), sub_self]
      exact zero_mem _
  have hbij : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun x hx => ?_, fun y => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (commute_delta P.commute n) x
      rw [hΦ, cycleClass_eq_zero] at hx
      obtain ⟨u, hu⟩ := hx
      obtain ⟨w, hw, hdw⟩ := hinj v v.2 (congrArg Subtype.val hv)
        ⟨u, u.2, congrArg Subtype.val hu⟩
      exact (cycleClass_eq_zero _).2 ⟨⟨w, hw⟩, Subtype.ext hdw⟩
    · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq (commute_delta P'.commute n) y
      obtain ⟨v, hv, hdv, u, hu, hdu⟩ := hsurj w w.2 (congrArg Subtype.val hw)
      refine ⟨cycleClass (commute_delta P.commute n) ⟨v, hv⟩ (Subtype.ext hdv), ?_⟩
      rw [hΦ]
      exact cycleClass_eq _ ⟨⟨u, hu⟩, Subtype.ext hdu⟩
  refine ⟨LinearEquiv.ofBijective Φ hbij, c, fun k x => ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv, hs, rfl⟩
    exact ⟨g v, by rw [← hgd, hv, map_zero], hf k v.1 v.2 hs, (hΦ v hv).symm⟩
  · rintro ⟨w, hw, hs, hwx⟩
    obtain ⟨v, hv, hdv, u, hu, hdu⟩ := hsurj w w.2 (congrArg Subtype.val hw)
    have hk : ∀ {i : ℤ} {a : B →₀ ZMod 2}, (U ^ n) a = 0 →
        (U ^ n) (a.filter (gr · = i)) = 0 := fun {i a} ha => by
      rw [← filter_apply (isHomogeneous_pow P.U_homogeneous n), ha, Finsupp.filter_zero]
    have hk' : (U' ^ n) (u.filter (gr' · = k + c + 1)) = 0 := by
      rw [← filter_apply (isHomogeneous_pow P'.U_homogeneous n), hu, Finsupp.filter_zero]
    have hd0 : δ (v.filter (gr · = k)) = 0 := by
      rw [← filter_apply P.differential_homogeneous, hdv, Finsupp.filter_zero]
    -- the part of degree `k + c` of `f v` is the image of the part of degree `k` of `v`
    have hfv : (f v).filter (gr' · = k + c) = f (v.filter (gr · = k)) := by
      have hsum : f v = ∑ i ∈ v.support.image gr, f (v.filter (gr · = i)) := by
        conv_lhs => rw [← sum_filter_degree (gr := gr) v]
        rw [map_sum]
      have hmul : ∀ i, (f (v.filter (gr · = i))).filter (gr' · = k + c) =
          if i = k then f (v.filter (gr · = i)) else 0 := fun i => by
        have hi := hf i _ (hk hv) (filter_mem_degree v i)
        split_ifs with hik
        · exact filter_eq_of_mem_supported (hik ▸ hi)
        · refine (filter_eq_zero_iff _ _).2 fun b hb => ?_
          refine (mem_supported' _ _).1 hi b fun hb' => hik ?_
          simp only [Set.mem_ofPred_eq] at hb'
          omega
      rw [hsum, filter_sum, Finset.sum_congr rfl fun i _ => hmul i, Finset.sum_ite_eq']
      split_ifs with hmemk
      · rfl
      · rw [show v.filter (gr · = k) = 0 from (filter_eq_zero_iff _ _).2 fun b hb =>
          by_contra fun hne => hmemk (Finset.mem_image.2 ⟨b, mem_support_iff.2 hne, hb⟩),
          map_zero]
    refine ⟨⟨v.filter (gr · = k), hk hv⟩, Subtype.ext hd0, filter_mem_degree v k, ?_⟩
    apply (LinearEquiv.ofBijective Φ hbij).injective
    rw [← hwx]
    refine (hΦ _ _).trans (cycleClass_eq _ ⟨⟨u.filter (gr' · = k + c + 1), hk'⟩, Subtype.ext ?_⟩)
    change δ' (u.filter (gr' · = k + c + 1)) = f (v.filter (gr · = k)) - w.1
    rw [← filter_apply P'.differential_homogeneous, add_neg_cancel_right, hdu, filter_sub, hfv,
      filter_eq_of_mem_supported hs]

end KnotFloer.SurgeryFormula
