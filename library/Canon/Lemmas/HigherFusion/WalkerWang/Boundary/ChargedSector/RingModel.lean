/-
Entangled rings of two-level sites in the product representation.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.ChargedSector.RingGeometry
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SiteOperators
import Canon.Lemmas.Quantum.Lattice.DressedEmbedding

/-!
# A stabiliser state on the rings

In the product representation the sites of each ring are entangled by a unitary, after which the
configuration zero is a joint eigenvector of the products of two signs in one ring, whereas one
sign makes it orthogonal to itself. A sign at a single site thus creates a charge of the ring,
which the product of two moves within it, as in the toric code.

## Main definitions

* `Quantum.Lattice.cnotGate`: the gate that entangles two sites.
* `HigherFusion.WalkerWang.ringEmbed`: the embeddings of the volumes after the entanglement.
* `HigherFusion.WalkerWang.stringOp`: the sign at one site in them, one link of a string.

## Main results

* `HigherFusion.WalkerWang.isQuasiLocalAlgebra_ringEmbed`
* `HigherFusion.WalkerWang.exists_stringOp_mul_single`
* `HigherFusion.WalkerWang.stringOp_conj_sign`
-/

namespace Quantum.Lattice

section Gate

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The controlled exchange made from two commuting involutions: `y` where `x` is `-1`. -/
noncomputable def cnotGate (x y : R) : R :=
  (1 / 2 : ℂ) • (1 + x) + y * ((1 / 2 : ℂ) • (1 - x))

/-- It is an involution that turns `z`, anticommuting with `y`, into `z x`. -/
theorem cnotGate_relations {x y z : R} (hx : x * x = 1) (hy : y * y = 1) (hxy : Commute x y)
    (hxz : Commute x z) (hzy : z * y = -(y * z)) :
    cnotGate x y * cnotGate x y = 1 ∧ cnotGate x y * x * cnotGate x y = x ∧
      cnotGate x y * z * cnotGate x y = z * x := by
  set p : R := (1 / 2 : ℂ) • (1 + x) with hp
  set q : R := (1 / 2 : ℂ) • (1 - x) with hq
  have hpp : p * p = p := by
    simp only [hp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hx]
    module
  have hqq : q * q = q := by
    simp only [hq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hx]
    module
  have hpq : p * q = 0 := by
    simp only [hp, hq, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hx]
    module
  have hqp : q * p = 0 := by
    simp only [hp, hq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hx]
    module
  have hpy : p * y = y * p := (((Commute.one_left y).add_left hxy).smul_left _).eq
  have hqy : q * y = y * q := (((Commute.one_left y).sub_left hxy).smul_left _).eq
  have hpz : z * p = p * z := ((((Commute.one_left z).add_left hxz).smul_left _).eq).symm
  have hqz : z * q = q * z := ((((Commute.one_left z).sub_left hxz).smul_left _).eq).symm
  have hsum : p + q = 1 := by
    simp only [hp, hq]
    module
  have hdiff : p - q = x := by
    simp only [hp, hq]
    module
  have hgg : (p + y * q) * (p + y * q) = 1 := by
    calc _ = p * p + (p * y) * q + y * (q * p) + y * (q * y) * q := by noncomm_ring
      _ = p * p + y * (p * q) + y * (q * p) + (y * y) * (q * q) := by
          rw [hpy, hqy]; noncomm_ring
      _ = 1 := by simp [hpp, hpq, hqp, hqq, hy, hsum]
  have hgx : Commute (cnotGate x y) x :=
    ((((Commute.one_left x).add_left (Commute.refl x)).smul_left _)).add_left
      (hxy.symm.mul_left (((Commute.one_left x).sub_left (Commute.refl x)).smul_left _))
  refine ⟨hgg, by rw [hgx.eq, mul_assoc, show cnotGate x y * cnotGate x y = 1 from hgg, mul_one],
    ?_⟩
  have h1 : (p + y * q) * z = z * (p - y * q) := by
    rw [add_mul, mul_sub, hpz, mul_assoc, ← hqz, ← mul_assoc, ← mul_assoc, hzy, neg_mul,
      sub_neg_eq_add]
  change (p + y * q) * z * (p + y * q) = z * x
  rw [h1, mul_assoc]
  congr 1
  calc (p - y * q) * (p + y * q) = p * p + (p * y) * q - y * (q * p) - y * (q * y) * q := by
        noncomm_ring
    _ = p * p + y * (p * q) - y * (q * p) - (y * y) * (q * q) := by
        rw [hpy, hqy]; noncomm_ring
    _ = x := by simp [hpp, hpq, hqp, hqq, hy, hdiff]

/-- It is self-adjoint. -/
theorem star_cnotGate [StarRing R] [StarModule ℂ R] {x y : R} (hx : star x = x) (hy : star y = y)
    (hxy : Commute x y) : star (cnotGate x y) = cnotGate x y := by
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  simp only [cnotGate, star_add, star_mul, star_smul, star_sub, star_one, hx, hy, h2]
  rw [(((Commute.one_left y).sub_left hxy).smul_left _).eq]

/-- One more gate after a unitary `v` that keeps `x` and `z`. -/
theorem cnotGate_step [StarRing R] [StarModule ℂ R] {x y z v : R} (hx : x * x = 1) (hy : y * y = 1)
    (hxs : star x = x) (hys : star y = y) (hxy : Commute x y) (hxz : Commute x z)
    (hzy : z * y = -(y * z)) (hv1 : star v * v = 1) (hv2 : v * star v = 1)
    (hvx : v * x * star v = x) (hvz : v * z * star v = z) :
    star (cnotGate x y * v) * (cnotGate x y * v) = 1 ∧
      cnotGate x y * v * star (cnotGate x y * v) = 1 ∧
      cnotGate x y * v * x * star (cnotGate x y * v) = x ∧
      cnotGate x y * v * z * star (cnotGate x y * v) = z * x ∧
      ∀ w, Commute x w → Commute y w → v * w * star v = w * x →
        cnotGate x y * v * w * star (cnotGate x y * v) = w * x := by
  obtain ⟨hgg, hgx, hgz⟩ := cnotGate_relations hx hy hxy hxz hzy
  have hgs := star_cnotGate hxs hys hxy
  set g := cnotGate x y with hg
  have hconj : ∀ w, g * v * w * star (g * v) = g * (v * w * star v) * g := fun w => by
    rw [star_mul, hgs]; simp only [mul_assoc]
  refine ⟨?_, ?_, by rw [hconj, hvx, hgx], by rw [hconj, hvz, hgz], fun w hxw hyw hw => ?_⟩
  · rw [star_mul, hgs, mul_assoc, ← mul_assoc g, hgg, one_mul, hv1]
  · rw [star_mul, hgs, mul_assoc, ← mul_assoc v, hv2, one_mul, hgg]
  have hgw : Commute g w :=
    ((((Commute.one_left w).add_left hxw).smul_left _)).add_left
      (hyw.mul_left (((Commute.one_left w).sub_left hxw).smul_left _))
  rw [hconj, hw, ← mul_assoc, hgw.eq, mul_assoc w, mul_assoc w, hgx]

/-- The gate lies in every star subalgebra with its two involutions. -/
theorem cnotGate_mem [StarRing R] [StarModule ℂ R] (K : StarSubalgebra ℂ R) {x y : R}
    (hx : x ∈ K) (hy : y ∈ K) : cnotGate x y ∈ K :=
  add_mem (SMulMemClass.smul_mem _ (add_mem (one_mem _) hx))
    (mul_mem hy (SMulMemClass.smul_mem _ (sub_mem (one_mem _) hx)))

end Gate

section Single

variable {V : Type} [DecidableEq V] {d : V → ℕ}

open scoped Classical in
/-- A sign fixes the configurations that are zero at its site. -/
theorem signAt_single (s : V) (h : d s = 2) {τ : FiniteConfig d} (hτ : (τ.1 s : ℕ) = 0) :
    (signAt s h : ConfigSpace d →L[ℂ] ConfigSpace d) (lp.single 2 τ 1) = lp.single 2 τ 1 := by
  refine lp.ext (funext fun σ => ?_)
  have h0 : Fin.cast h (τ.1 s) = 0 := Fin.ext hτ
  by_cases hoff : ∀ y ≠ s, σ.1 y = τ.1 y
  · refine (entry_siteMatrix s h _ σ τ hoff).trans ?_
    rw [h0, lp.single_apply, Pi.single_apply]
    by_cases hs : σ = τ
    · subst hs
      rw [h0]
      simp
    · rw [if_neg hs]
      have hne : Fin.cast h (σ.1 s) ≠ 0 := fun e => hs (Subtype.ext (funext fun y => by
        by_cases hy : y = s
        · subst hy
          exact Fin.cast_injective h (e.trans h0.symm)
        · exact hoff y hy))
      obtain ⟨k, hk⟩ : ∃ k, Fin.cast h (σ.1 s) = k := ⟨_, rfl⟩
      rw [hk] at hne ⊢
      fin_cases k <;> simp_all
  · change configOp _ (lp.single 2 τ 1) σ = _
    rw [configOp_apply_single, if_neg fun hh => hoff fun y hy =>
      hh y (Finset.mem_singleton.not.2 hy)]
    rw [lp.single_apply, Pi.single_apply, if_neg fun e => hoff fun y _ => by rw [e]]

/-- An observable of one site lies in every volume over it. -/
theorem siteMatrix_mem_localRange (hd : ∀ x, 1 ≤ d x) {X : Finset V} {s : V} (hs : s ∈ X)
    (h : d s = 2) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    siteMatrix s h m ∈ localRange (configEmbed d) X :=
  (isQuasiLocalAlgebra_configEmbed hd).monotone_localRange (Finset.singleton_subset_iff.2 hs)
    ⟨Matrix.toEuclideanCLM (𝕜 := ℂ) (m.submatrix (siteEquiv s h) (siteEquiv s h)), rfl⟩

end Single

end Quantum.Lattice

open Quantum.Lattice

namespace HigherFusion.WalkerWang

variable {d : Site → ℕ} (hd : ∀ s, 1 ≤ d s) (h2 : ∀ c, d (ringSite c) = 2)

include hd in
/-- Sites of a set can be entangled with one more so that the sign at each of them gets the flip
of that one as a factor, and this flip is kept. -/
theorem exists_entangler (h : ℤ × ℤ) (E : Finset (ℤ × ℤ)) (hE : h ∉ E) :
    ∃ v ∈ localRange (configEmbed d) (insert (ringSite h) (E.image ringSite)),
      star v * v = 1 ∧ v * star v = 1 ∧
      v * flipAt (ringSite h) (h2 h) * star v = flipAt (ringSite h) (h2 h) ∧
      ∀ a ∈ E, v * signAt (ringSite a) (h2 a) * star v =
        signAt (ringSite a) (h2 a) * flipAt (ringSite h) (h2 h) := by
  classical
  have hι := isQuasiLocalAlgebra_configEmbed hd
  induction E using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp, by simp, by simp, by simp⟩
  | insert a E ha ih =>
    obtain ⟨hha, hhE⟩ : h ≠ a ∧ h ∉ E := by simpa using hE
    obtain ⟨v, hv, hv1, hv2, hvx, hvz⟩ := ih hhE
    set x := flipAt (ringSite h) (h2 h) with hx
    set y := flipAt (ringSite a) (h2 a) with hy
    set z := signAt (ringSite a) (h2 a) with hz
    obtain ⟨-, hxx, -, -, -, -, hxs, -⟩ := siteMatrix_products (ringSite h) (h2 h)
    obtain ⟨-, hyy, hzy, -, -, -, hys, -⟩ := siteMatrix_products (ringSite a) (h2 a)
    have hne : ringSite h ≠ ringSite a := ringSite_injective.ne hha
    have hxy : Commute x y := commute_siteMatrix hd _ _ hne _ _
    have hxz : Commute x z := commute_siteMatrix hd _ _ hne _ _
    have hdisj : Disjoint (insert (ringSite h) (E.image ringSite)) {ringSite a} := by
      refine Finset.disjoint_singleton_right.2 ?_
      simp only [Finset.mem_insert, Finset.mem_image, not_or]
      exact ⟨hne.symm, fun ⟨c, hc, hce⟩ => ha (ringSite_injective hce ▸ hc)⟩
    have hzmem : z ∈ localRange (configEmbed d) {ringSite a} :=
      siteMatrix_mem_localRange hd (Finset.mem_singleton_self _) _ _
    have hvzc : Commute v z := hι.isLocalNet_localRange.commute hdisj v hv z hzmem
    obtain ⟨h1, h1', h3, h4, h5⟩ := cnotGate_step hxx hyy hxs hys hxy hxz hzy hv1 hv2 hvx
      (by rw [hvzc.eq, mul_assoc, hv2, mul_one])
    have hsub : insert (ringSite h) (E.image ringSite) ⊆
        insert (ringSite h) ((insert a E).image ringSite) :=
      Finset.insert_subset_insert _ (Finset.image_mono _ (Finset.subset_insert a E))
    refine ⟨cnotGate x y * v, mul_mem (cnotGate_mem _ ?_ ?_) (hι.monotone_localRange hsub hv),
      h1, h1', h3, fun b hb => ?_⟩
    · exact siteMatrix_mem_localRange hd (Finset.mem_insert_self _ _) _ _
    · exact siteMatrix_mem_localRange hd
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_insert_self a E))) _ _
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact h4
    · have hba : b ≠ a := fun e => ha (e ▸ hb)
      have hbh : b ≠ h := fun e => hhE (e ▸ hb)
      exact h5 _ (commute_siteMatrix hd _ _ (ringSite_injective.ne hbh.symm) _ _)
        (commute_siteMatrix hd _ _ (ringSite_injective.ne hba.symm) _ _) (hvz b hb)

include hd in
/-- The unitary that entangles a ring. -/
theorem exists_ringUnitary (n : ℕ) : ∃ u : unitary (configAlgebra d),
    (u : configAlgebra d) ∈ localRange (configEmbed d) (ringSites n) ∧
      ∀ c, ringIndex (ringSite c) = n →
        (u : configAlgebra d) * signAt (ringSite c) (h2 c) * star (u : configAlgebra d) =
          (if c = ((n : ℤ), 0) then 1 else signAt (ringSite c) (h2 c)) *
            flipAt (hubSite n) (h2 _) := by
  classical
  have hι := isQuasiLocalAlgebra_configEmbed hd
  set h : ℤ × ℤ := ((n : ℤ), 0) with hh
  set E := ((Finset.Icc (-(n : ℤ)) n) ×ˢ (Finset.Icc (-(n : ℤ)) n)).filter
    fun c => ringIndex (ringSite c) = n ∧ c ≠ h with hE
  obtain ⟨v, hv, hv1, hv2, hvx, hvz⟩ := exists_entangler hd h2 h E (by simp [hE])
  have hsub : insert (ringSite h) (E.image ringSite) ⊆ ringSites n := by
    refine Finset.insert_subset (mem_ringSites.2 (ringIndex_hubSite n)) ?_
    intro s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    exact mem_ringSites.2 (Finset.mem_filter.1 hc).2.1
  set k : ℂ := Complex.ofReal (Real.sqrt 2)⁻¹ with hk
  have hk2 : k * k = 1 / 2 := by
    rw [hk, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    push_cast
    ring
  set m : Matrix (Fin 2) (Fin 2) ℂ := k • !![1, 1; 1, -1] with hm
  set H := siteMatrix (ringSite h) (h2 h) m with hH
  have hks : star k = k := by simp [hk]
  have hms : star m = m := by
    rw [hm, star_smul, hks]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hmm : m * m = 1 := by
    rw [hm, smul_mul_smul_comm, hk2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hmz : m * !![1, 0; 0, -1] * m = !![0, 1; 1, 0] := by
    rw [hm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hk2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hHs : star H = H := by rw [hH, ← map_star, hms]
  have hHH : H * H = 1 := by rw [hH, ← map_mul, hmm, map_one]
  have hHmem : H ∈ localRange (configEmbed d) (ringSites n) :=
    siteMatrix_mem_localRange hd (mem_ringSites.2 (ringIndex_hubSite n)) _ _
  refine ⟨⟨v * H, Unitary.mem_iff.2 ⟨?_, ?_⟩⟩,
    mul_mem (hι.monotone_localRange hsub hv) hHmem, fun c hc => ?_⟩
  · rw [star_mul, hHs, mul_assoc, ← mul_assoc (star v), hv1, one_mul, hHH]
  · rw [star_mul, hHs, mul_assoc, ← mul_assoc H, hHH, one_mul, hv2]
  change v * H * signAt (ringSite c) (h2 c) * star (v * H) = _
  rw [star_mul, hHs]
  by_cases hch : c = h
  · subst hch
    rw [if_pos rfl, one_mul]
    rw [show v * H * signAt (ringSite h) (h2 h) * (H * star v) =
      v * (H * signAt (ringSite h) (h2 h) * H) * star v by simp only [mul_assoc]]
    rw [show H * signAt (ringSite h) (h2 h) * H = flipAt (ringSite h) (h2 h) by
      rw [hH, signAt, ← map_mul, ← map_mul, hmz]; rfl]
    exact hvx
  · rw [if_neg hch]
    have hc' : Commute H (signAt (ringSite c) (h2 c)) :=
      commute_siteMatrix hd _ _ (ringSite_injective.ne (Ne.symm hch)) _ _
    rw [mul_assoc v, hc'.eq, ← mul_assoc v, mul_assoc (v * _), ← mul_assoc H, hHH, one_mul]
    refine hvz c (Finset.mem_filter.2 ⟨?_, hc, hch⟩)
    simp only [ringIndex, basePoint] at hc
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega

/-- The entangling unitary of a ring. -/
noncomputable def ringUnitary (n : ℕ) : unitary (configAlgebra d) :=
  (exists_ringUnitary hd h2 n).choose

/-- The embeddings of the volumes after the entanglement of all rings. -/
noncomputable def ringEmbed : ∀ X : Finset Site, VolumeOp d X →⋆ₐ[ℂ] configAlgebra d :=
  dressEmbed (configEmbed d) ringIndex (ringUnitary hd h2)

/-- They make a quasi-local algebra. -/
theorem isQuasiLocalAlgebra_ringEmbed : IsQuasiLocalAlgebra d (ringEmbed hd h2) :=
  isQuasiLocalAlgebra_dressEmbed (isQuasiLocalAlgebra_configEmbed hd)
    (fun _ _ => ringIndex_eq_of_mem) fun n => (exists_ringUnitary hd h2 n).choose_spec.1

/-- The sign at the site of `c` after the entanglement: one link of a string. -/
noncomputable def stringOp (c : ℤ × ℤ) : configAlgebra d :=
  (ringUnitary hd h2 (ringIndex (ringSite c)) : configAlgebra d) * signAt (ringSite c) (h2 c) *
    star (ringUnitary hd h2 (ringIndex (ringSite c)) : configAlgebra d)

/-- A link is an observable of its site. -/
theorem exists_ringEmbed_eq_stringOp (c : ℤ × ℤ) :
    ∃ a, ringEmbed hd h2 {ringSite c} a = stringOp hd h2 c := by
  refine ⟨_, dressEmbed_eq (isQuasiLocalAlgebra_configEmbed hd)
    (fun _ _ => ringIndex_eq_of_mem) (fun n => (exists_ringUnitary hd h2 n).choose_spec.1) _
    (n := ringIndex (ringSite c)) fun s hs => ?_⟩
  rw [Finset.mem_singleton.1 hs]

/-- A link in the old operators: the flip of the chosen site of its ring, times its own sign if
it is another site. -/
theorem stringOp_eq {n : ℕ} {c : ℤ × ℤ} (hc : ringIndex (ringSite c) = n) :
    stringOp hd h2 c = (if c = ((n : ℤ), 0) then 1 else signAt (ringSite c) (h2 c)) *
      flipAt (hubSite n) (h2 _) := by
  subst hc
  exact (exists_ringUnitary hd h2 _).choose_spec.2 c rfl

/-- The two laws of a link. -/
theorem stringOp_mul_self (c : ℤ × ℤ) :
    stringOp hd h2 c * stringOp hd h2 c = 1 ∧ star (stringOp hd h2 c) = stringOp hd h2 c := by
  obtain ⟨hzz, -, -, -, -, hzs, -⟩ := siteMatrix_products (ringSite c) (h2 c)
  set u := (ringUnitary hd h2 (ringIndex (ringSite c)) : configAlgebra d) with hu
  have hu1 : star u * u = 1 := Unitary.coe_star_mul_self _
  have hu2 : u * star u = 1 := Unitary.coe_mul_star_self _
  refine ⟨?_, ?_⟩
  · change u * _ * star u * (u * _ * star u) = 1
    rw [show u * signAt (ringSite c) (h2 c) * star u * (u * signAt (ringSite c) (h2 c) * star u) =
      u * (signAt (ringSite c) (h2 c) * (star u * u) * signAt (ringSite c) (h2 c)) * star u by
        simp only [mul_assoc], hu1, mul_one, hzz, mul_one, hu2]
  · change star (u * _ * star u) = u * _ * star u
    rw [star_mul, star_mul, star_star, hzs, mul_assoc]

/-- All links commute. -/
theorem commute_stringOp (c c' : ℤ × ℤ) : Commute (stringOp hd h2 c) (stringOp hd h2 c') := by
  by_cases h : c = c'
  · rw [h]
  obtain ⟨a, ha⟩ := exists_ringEmbed_eq_stringOp hd h2 c
  obtain ⟨a', ha'⟩ := exists_ringEmbed_eq_stringOp hd h2 c'
  rw [← ha, ← ha']
  exact (isQuasiLocalAlgebra_ringEmbed hd h2).commute_apply
    (Finset.disjoint_singleton.2 (ringSite_injective.ne h)) a a'

open scoped Classical in
/-- Far out, two links of one ring together fix a given configuration. -/
theorem exists_stringOp_mul_single (τ : FiniteConfig d) :
    ∃ K, ∀ c c', ringIndex (ringSite c) = ringIndex (ringSite c') →
      K ≤ ringIndex (ringSite c) →
        ((stringOp hd h2 c * stringOp hd h2 c' : configAlgebra d) :
          ConfigSpace d →L[ℂ] ConfigSpace d) (lp.single 2 τ 1) = lp.single 2 τ 1 := by
  refine ⟨τ.2.toFinset.sup ringIndex + 1, fun c c' he hK => ?_⟩
  set n := ringIndex (ringSite c) with hn
  set x := flipAt (hubSite n) (h2 _) with hx
  set w : ℤ × ℤ → configAlgebra d := fun b =>
    if b = ((n : ℤ), 0) then 1 else signAt (ringSite b) (h2 b) with hw
  have hfix : ∀ b, ringIndex (ringSite b) = n →
      (w b : ConfigSpace d →L[ℂ] ConfigSpace d) (lp.single 2 τ 1) = lp.single 2 τ 1 := by
    intro b hb
    simp only [hw]
    split_ifs
    · rfl
    · refine signAt_single _ _ ?_
      by_contra hne
      have := Finset.le_sup (f := ringIndex) (τ.2.mem_toFinset.2 hne)
      omega
  have hcomm : Commute x (w c') := by
    simp only [hw]
    split_ifs with hb
    · exact Commute.one_right _
    · exact commute_siteMatrix hd _ _ (ringSite_injective.ne (Ne.symm hb)) _ _
  have hxx : x * x = 1 := (siteMatrix_products _ _).2.1
  rw [stringOp_eq hd h2 hn.symm, stringOp_eq hd h2 he.symm,
    show w c * x * (w c' * x) = w c * w c' by
      rw [mul_assoc, ← mul_assoc x, hcomm.eq, mul_assoc (w c'), hxx, mul_one]]
  rw [MulMemClass.coe_mul, mul_apply_eq_comp, hfix c' he.symm, hfix c hn.symm]

/-- A link changes the old sign at the chosen site of its own ring, and of no other. -/
theorem stringOp_conj_sign (c : ℤ × ℤ) (n : ℕ) :
    stringOp hd h2 c * signAt (hubSite n) (h2 _) * stringOp hd h2 c =
      if ringIndex (ringSite c) = n then -signAt (hubSite n) (h2 _)
      else signAt (hubSite n) (h2 _) := by
  set z := signAt (hubSite n) (h2 _) with hz
  obtain ⟨hzz, -, -, -, -, -, -⟩ := siteMatrix_products (hubSite n) (h2 _)
  have hS : stringOp hd h2 c * stringOp hd h2 c = 1 := (stringOp_mul_self hd h2 c).1
  set k := ringIndex (ringSite c) with hk
  have hw : Commute z (if c = ((k : ℤ), 0) then 1 else signAt (ringSite c) (h2 c)) := by
    split_ifs
    · exact Commute.one_right _
    · by_cases hcn : c = ((n : ℤ), 0)
      · subst hcn
        exact Commute.refl _
      · exact commute_siteMatrix hd _ _ (ringSite_injective.ne (Ne.symm hcn)) _ _
  have hS' := stringOp_eq hd h2 hk.symm
  split_ifs with hkn
  · have hxz : flipAt (hubSite k) (h2 _) * z = -(z * flipAt (hubSite k) (h2 _)) := by
      subst hkn
      rw [(siteMatrix_products (hubSite k) (h2 _)).2.2.1, neg_neg]
    have hanti : stringOp hd h2 c * z = -(z * stringOp hd h2 c) := by
      rw [hS', mul_assoc, hxz, mul_neg, ← mul_assoc, ← hw.eq, mul_assoc]
    rw [hanti, neg_mul, mul_assoc, hS, mul_one]
  · have hne : hubSite n ≠ hubSite k := fun e => hkn (by
      rw [← ringIndex_hubSite k, ← e, ringIndex_hubSite n])
    have hc : Commute z (stringOp hd h2 c) := by
      rw [hS']
      exact hw.mul_right (commute_siteMatrix hd _ _ hne _ _)
    rw [← hc.eq, mul_assoc, hS, mul_one]

end HigherFusion.WalkerWang
