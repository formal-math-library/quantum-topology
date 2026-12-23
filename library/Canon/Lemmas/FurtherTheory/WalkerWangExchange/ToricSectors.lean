/-
The charged sectors of the toric code on the boundary plane.
-/
import Canon.Lemmas.FurtherTheory.WalkerWangExchange.ToricModel
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.SectorIsometry

/-!
# Sectors of the toric code on the boundary plane

The operators of the qubits generate a quasi-local algebra over the semion sites, represented on
the functions of the bit strings. Two strings of one kind in a cone multiply to an element of the
von Neumann algebra of that cone, as finite products of its edges agree with them on all finite
data. So conjugation by one string is an endomorphism of the auxiliary algebra, localised about
its ray and transportable to every cone, and it changes a parity that the auxiliary algebra
conserves.

## Main definitions

* `FurtherTheory.WalkerWangExchange.stringSector`: the sector of a charge or a flux.
* `FurtherTheory.WalkerWangExchange.stringTransporter`: the transporters between two rays.

## Main results

* `FurtherTheory.WalkerWangExchange.isTransporter_stringTransporter`
* `FurtherTheory.WalkerWangExchange.isSector_stringSector`
* `FurtherTheory.WalkerWangExchange.intertwiner_id_stringSector_eq_zero`: the sectors are charged.
-/

open HigherFusion.WalkerWang Quantum.Lattice

open scoped Classical

namespace FurtherTheory.WalkerWangExchange

section Family

variable {K : Type*} [DecidableEq K] (F : PauliFamily K) {I : Type*} [Fintype I] [DecidableEq I]

/-- The first operators are combinations of the units. -/
theorem zOp_eq_sum_unit (f : I → K) (w : I → ZMod 2) :
    F.zOp f w = ∑ u, signOf (u ⬝ᵥ w) • F.unit f u u := by
  simp only [PauliFamily.unit, ZModModule.add_self, F.xOp_zero, mul_one, Finset.smul_sum,
    smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (signOf (_ ⬝ᵥ w)), ← Finset.sum_smul]
  simp only [mul_assoc, ← signOf_add, ← dotProduct_add, ← Finset.mul_sum, sum_signOf_dotProduct]
  rw [Fintype.sum_eq_single w fun w' hw' => by
    rw [if_neg fun h => hw' ?_, mul_zero, zero_smul]
    rw [← sub_eq_zero, ← h]
    exact funext fun i => by simp [CharTwo.sub_eq_add, add_comm]]
  rw [if_pos (ZModModule.add_self w), inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- The second operators are combinations of the units. -/
theorem xOp_eq_sum_unit (f : I → K) (a : I → ZMod 2) :
    F.xOp f a = ∑ v, F.unit f (v + a) v := by
  have e : ∀ v : I → ZMod 2, v + a + v = a := fun v => by
    rw [add_right_comm, ZModModule.add_self, zero_add]
  simp only [PauliFamily.unit, e, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [add_dotProduct, signOf_add, mul_comm (signOf (_ ⬝ᵥ _)) (signOf (a ⬝ᵥ _)),
    ← Finset.sum_smul, ← Finset.mul_sum, sum_signOf_dotProduct]
  rw [Fintype.sum_eq_single 0 fun w hw => by rw [if_neg hw, mul_zero, zero_smul], if_pos rfl,
    dotProduct_zero, signOf_zero, one_mul, F.zOp_zero, one_mul, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

end Family

/-- The functions of the bit strings. -/
abbrev ToricSpace : Type := BitSpace Qubit

/-- The quasi-local algebra of the qubits. -/
noncomputable abbrev toricAlgebra : StarSubalgebra ℂ (ToricSpace →L[ℂ] ToricSpace) :=
  toricFamily.algebra localDim_semion_eq

/-- It is quasi-local over the semion sites. -/
theorem isQuasiLocal_toric :
    IsQuasiLocalAlgebra (localDim FusionTheory.semion) (toricFamily.embed localDim_semion_eq) :=
  toricFamily.isQuasiLocalAlgebra_embed localDim_semion_eq

/-- Its representation by itself. -/
noncomputable abbrev toricRep : toricAlgebra →⋆ₐ[ℂ] (ToricSpace →L[ℂ] ToricSpace) :=
  toricAlgebra.subtype

/-- The auxiliary algebra for the south. -/
noncomputable abbrev toricAux : StarSubalgebra ℂ (ToricSpace →L[ℂ] ToricSpace) :=
  auxiliaryAlgebra isQuasiLocal_toric toricRep south

/-- The sites over a set of lattice points. -/
abbrev over (S : Set (ℤ × ℤ)) : Set Site := {s | planePoint s ∈ S}

/-- The von Neumann algebra over a set of lattice points. -/
noncomputable abbrev toricRegion (S : Set (ℤ × ℤ)) : VonNeumannAlgebra ToricSpace :=
  regionVonNeumann isQuasiLocal_toric toricRep (over S)

/-- The lattice points in a cone. -/
abbrev conePoints (C : Cone south) : Set (ℤ × ℤ) := {p | InCone C p}

/-- A sum is a product up to a sign. -/
theorem shift_add_eq {K : Type*} (P Q : Pauli K) :
    shift (P + Q) = signOf (P.2 Q.1) • (shift P * shift Q) := by
  rw [shift_mul, smul_smul, signOf_mul_self, one_smul]

/-- What pairs evenly with the operators of the qubits over a set does so with their products. -/
theorem pairing_localPaulis {P : Pauli Qubit} {S : Set (ℤ × ℤ)}
    (h : ∀ q : Qubit, planePoint q.1 ∈ S → pairing P (zGen q) = 0 ∧ pairing P (xGen q) = 0) :
    ∀ Q ∈ localPaulis S, pairing P Q = 0 := by
  intro Q hQ
  induction hQ using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨q, hq, rfl | rfl⟩ := hQ
    exacts [(h q hq).1, (h q hq).2]
  | zero => simp [pairing]
  | add Q Q' _ _ hQ hQ' => rw [pairing_add_right, hQ, hQ', add_zero]
  | smul c Q _ hQ =>
    rcases eq_zero_or_one c with rfl | rfl
    · simp [pairing]
    · rwa [one_smul]

/-- The operators of a qubit are observables of its site. -/
theorem shift_gen_mem_range (q : Qubit) :
    (∃ a, toricFamily.rep localDim_semion_eq {q.1} a = shift (zGen q)) ∧
      ∃ a, toricFamily.rep localDim_semion_eq {q.1} a = shift (xGen q) := by
  let f : PauliFamily.VolumeQubit bitCount {q.1} → Qubit := PauliFamily.qubitIncl {q.1}
  let i : PauliFamily.VolumeQubit bitCount {q.1} :=
    ⟨⟨q.1, Finset.mem_singleton_self _⟩, q.2⟩
  set R := (toricFamily.rep localDim_semion_eq {q.1}).range with hR
  have hu : ∀ u v, toricFamily.unit f u v ∈ R := fun u v =>
    ⟨matrixUnit {q.1} ((PauliFamily.configBits localDim_semion_eq _).symm u)
      ((PauliFamily.configBits localDim_semion_eq _).symm v), by
      change toricFamily.rep localDim_semion_eq {q.1} _ = _
      rw [toricFamily.rep_matrixUnit, PauliFamily.configUnit, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]⟩
  have hfam : ∀ g : Qubit → Pauli Qubit, famSum (g ∘ f) (Pi.single i 1) = g q := fun g => by
    simp [famSum, Pi.single_apply, ite_smul, f, i, PauliFamily.qubitIncl]
  refine ⟨?_, ?_⟩
  · have e : toricFamily.zOp f (Pi.single i 1) = shift (zGen q) := congrArg shift (hfam zGen)
    rw [← e, zOp_eq_sum_unit]
    exact sum_mem fun u _ => SMulMemClass.smul_mem (s := R) _ (hu u u)
  · have e : toricFamily.xOp f (Pi.single i 1) = shift (xGen q) := congrArg shift (hfam xGen)
    rw [← e, xOp_eq_sum_unit]
    exact sum_mem fun v _ => hu _ v

/-- Products over a set are observables of it. -/
theorem exists_apply_eq_shift {S : Set (ℤ × ℤ)} {P : Pauli Qubit} (hP : P ∈ localPaulis S) :
    ∃ a ∈ isQuasiLocal_toric.regionAlgebra (over S), toricRep a = shift P := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨q, hq, hP⟩ := hP
    obtain ⟨a, ha⟩ : ∃ a, toricFamily.rep localDim_semion_eq {q.1} a = shift P := by
      rcases hP with rfl | rfl
      exacts [(shift_gen_mem_range q).1, (shift_gen_mem_range q).2]
    exact ⟨toricFamily.embed localDim_semion_eq {q.1} a,
      apply_mem_regionAlgebra isQuasiLocal_toric _ (by simpa using hq) a, ha⟩
  | zero => exact ⟨1, one_mem _, by rw [map_one, shift_zero]⟩
  | add P Q _ _ hP hQ =>
    obtain ⟨a, ha, ha'⟩ := hP
    obtain ⟨b, hb, hb'⟩ := hQ
    exact ⟨signOf (P.2 Q.1) • (a * b), SMulMemClass.smul_mem _ (mul_mem ha hb), by
      rw [map_smul, map_mul, ha', hb', shift_add_eq]⟩
  | smul c P _ hP =>
    rcases eq_zero_or_one c with rfl | rfl
    · exact ⟨1, one_mem _, by rw [map_one, zero_smul, shift_zero]⟩
    · rwa [one_smul]

/-- Commuting with a signed translation passes to the adjoint. -/
theorem commute_star_shift {y : ToricSpace →L[ℂ] ToricSpace} {P : Pauli Qubit}
    (h : Commute y (shift P)) : Commute (star y) (shift P) := by
  have h' := (h.smul_right (signOf (P.2 P.1))).star_star
  rwa [← star_shift, star_star] at h'

/-- What commutes with the products over a set commutes with its observables. -/
theorem commute_apply {y : ToricSpace →L[ℂ] ToricSpace} {S : Set (ℤ × ℤ)}
    (h : ∀ P ∈ localPaulis S, Commute y (shift P)) {a : toricAlgebra}
    (ha : a ∈ isQuasiLocal_toric.regionAlgebra (over S)) : Commute y (toricRep a) := by
  have hle : isQuasiLocal_toric.regionAlgebra (over S) ≤
      (StarSubalgebra.centralizer ℂ {y}).comap toricRep := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) ?_
    · rintro _ hb
      obtain ⟨X, hX, b, rfl⟩ := Set.mem_iUnion₂.1 hb
      have key : ∀ b, Commute y (toricFamily.rep localDim_semion_eq X b) := by
        intro b
        change Commute y (∑ u, ∑ v, opMatrix b u v •
            toricFamily.configUnit localDim_semion_eq X u v)
        refine Commute.sum_right _ _ _ fun u _ => Commute.sum_right _ _ _ fun v _ =>
          Commute.smul_right ?_ _
        simp only [PauliFamily.configUnit, PauliFamily.unit]
        refine (Commute.sum_right _ _ _ fun w _ => Commute.smul_right ?_ _).smul_right _
        refine Commute.mul_right (h _ ?_) (h _ ?_) <;>
          refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exacts [⟨_, hX i.1.2, Or.inl rfl⟩, ⟨_, hX i.1.2, Or.inr rfl⟩]
      refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
      rintro g (rfl : g = y)
      refine ⟨(key b).eq, ?_⟩
      have hstar := (key (star b)).star_star
      rw [map_star, star_star] at hstar
      exact hstar.eq
    · change IsClosed (toricRep ⁻¹' (StarSubalgebra.centralizer ℂ {y} : Set _))
      rw [StarSubalgebra.coe_centralizer]
      exact (Set.isClosed_centralizer _).preimage continuous_subtype_val
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 (hle ha) y rfl).1

/-- What commutes with the products over a set commutes with its von Neumann algebra. -/
theorem commute_region {y x : ToricSpace →L[ℂ] ToricSpace} {S : Set (ℤ × ℤ)}
    (h : ∀ P ∈ localPaulis S, Commute y (shift P)) (hx : x ∈ toricRegion S) : Commute y x := by
  have hy : y ∈ (StarSubalgebra.centralizer ℂ (Set.range (toricRep.comp
      (isQuasiLocal_toric.regionAlgebra (over S)).subtype)) :
        StarSubalgebra ℂ (ToricSpace →L[ℂ] ToricSpace)) := by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    refine ⟨(commute_apply h ha).symm.eq, ?_⟩
    have := (commute_apply h (star_mem ha)).symm.eq
    rwa [map_star] at this
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 hx _ hy).1

/-- What commutes with the commutant of the products over a set is in its von Neumann algebra. -/
theorem mem_region {x : ToricSpace →L[ℂ] ToricSpace} {S : Set (ℤ × ℤ)}
    (h : ∀ y, (∀ P ∈ localPaulis S, Commute y (shift P)) → Commute y x) : x ∈ toricRegion S := by
  refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun g hg => ?_
  have hgP : ∀ P ∈ localPaulis S, Commute g (shift P) := fun P hP => by
    obtain ⟨a, ha, he⟩ := exists_apply_eq_shift hP
    rw [← he]
    exact ((((StarSubalgebra.mem_centralizer_iff ℂ).1 hg) _ ⟨⟨a, ha⟩, rfl⟩).1).symm
  exact ⟨(h g hgP).eq, (h _ fun P hP => commute_star_shift (hgP P hP)).eq⟩

/-- The products over a larger set contain those over a smaller one. -/
theorem localPaulis_mono {S S' : Set (ℤ × ℤ)} (h : S ⊆ S') : localPaulis S ≤ localPaulis S' :=
  Submodule.span_mono fun _ ⟨q, hq, hP⟩ => ⟨q, h hq, hP⟩

/-- A product is in the auxiliary algebra. -/
theorem shift_mem_aux {S : Set (ℤ × ℤ)} {P : Pauli Qubit} (hP : P ∈ localPaulis S) :
    shift P ∈ toricAux := by
  obtain ⟨a, -, ha⟩ := exists_apply_eq_shift hP
  exact ha ▸ apply_mem_auxiliaryAlgebra isQuasiLocal_toric toricRep south a

/-- The auxiliary algebra commutes with what commutes with all products. -/
theorem commute_aux {y x : ToricSpace →L[ℂ] ToricSpace}
    (h : ∀ P ∈ localPaulis Set.univ, Commute y (shift P)) (hx : x ∈ toricAux) : Commute y x := by
  have hle : toricAux ≤ StarSubalgebra.centralizer ℂ {y} := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) ?_
    · refine Set.iUnion_subset fun C z hz => (StarSubalgebra.mem_centralizer_iff ℂ).2 ?_
      rintro g (rfl : g = y)
      have hC : ∀ P ∈ localPaulis (conePoints C), Commute g (shift P) := fun P hP =>
        h P (localPaulis_mono (Set.subset_univ _) hP)
      exact ⟨(commute_region hC hz).eq,
        (commute_region (fun P hP => commute_star_shift (hC P hP)) hz).eq⟩
    · rw [StarSubalgebra.coe_centralizer]
      exact Set.isClosed_centralizer _
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).1 (hle hx) y rfl).1

section Cones

/-- A cone over more sites contains more points. -/
theorem inCone_of_sites_subset {C G : Cone south} (h : C.sites ⊆ G.sites) {p : ℤ × ℤ}
    (hp : InCone C p) : InCone G p :=
  (mem_sites_iff G (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).1
    (h ((mem_sites_iff C (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 hp))

/-- A wider arc from one apex holds more points. -/
theorem inCone_mono {C G : Cone south} (ha : C.apex = G.apex) (hs : G.start ≤ C.start)
    (hf : C.finish ≤ G.finish) {p : ℤ × ℤ} (hp : InCone C p) : InCone G p := by
  obtain ⟨t, ⟨h₁, h₂⟩, r, hr, hx, hy⟩ := hp
  exact ⟨t, ⟨hs.trans_lt h₁, h₂.trans_le hf⟩, r, hr, ha ▸ hx, ha ▸ hy⟩

/-- A ray stays in a wider cone. -/
theorem RayIn.mono {C G : Cone south} {r : Ray} (h : RayIn C r) (ha : C.apex = G.apex)
    (hs : G.start ≤ C.start) (hf : C.finish ≤ G.finish) : RayIn G r :=
  ⟨hs.trans_lt h.start_lt, h.lt_finish.trans_le hf,
      fun p hp => inCone_mono ha hs hf (h.inCone p hp)⟩

/-- A ray in a pushed cone is one in the cone. -/
theorem RayIn.of_push {C : Cone south} {t : ℝ} (ht : 0 ≤ t) {r : Ray} (h : RayIn (C.push t) r) :
    RayIn C r :=
  ⟨h.start_lt, h.lt_finish,
    fun p hp => inCone_of_sites_subset (C.sites_push_subset ht) (h.inCone p hp)⟩

/-- Two rays of cones are rays of one cone. -/
theorem exists_rayIn_both {C C' : Cone south} {r r' : Ray} (hr : RayIn C r) (hr' : RayIn C' r') :
    ∃ G, RayIn G r ∧ RayIn G r' := by
  obtain ⟨G, hG, hG'⟩ := Cone.exists_supset C C'
  let G' : Cone south := ⟨G.apex,
      min G.start (min ((south + r.angle) / 2) ((south + r'.angle) / 2)),
    max G.finish (max ((south + 2 * Real.pi + r.angle) / 2) ((south + 2 * Real.pi + r'.angle) / 2)),
    lt_min G.lt_start (lt_min (by linarith [r.south_lt]) (by linarith [r'.south_lt])),
    lt_of_le_of_lt (min_le_left _ _) (lt_of_lt_of_le G.start_lt_finish (le_max_left _ _)),
    max_lt G.finish_lt (max_lt (by linarith [r.lt_south]) (by linarith [r'.lt_south]))⟩
  have hmem : ∀ p, InCone G p → InCone G' p := fun p hp =>
    inCone_mono (C := G) (G := G') rfl (min_le_left _ _) (le_max_left _ _) hp
  refine ⟨G', ⟨?_, ?_, fun p hp => hmem p (inCone_of_sites_subset hG (hr.inCone p hp))⟩,
    ⟨?_, ?_, fun p hp => hmem p (inCone_of_sites_subset hG' (hr'.inCone p hp))⟩⟩
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith [r.south_lt])
  · exact lt_of_lt_of_le (by linarith [r.lt_south]) ((le_max_left _ _).trans (le_max_right _ _))
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith [r'.south_lt])
  · exact lt_of_lt_of_le (by linarith [r'.lt_south]) ((le_max_right _ _).trans (le_max_right _ _))

/-- Every cone holds a ray. -/
theorem exists_rayIn_any (C : Cone south) : ∃ r, RayIn C r := by
  obtain ⟨φ, h₁, h₂, hn⟩ : ∃ φ, C.start < φ ∧ φ < C.finish ∧ φ ≠ Real.pi / 2 := by
    have := C.start_lt_finish
    by_cases h : (C.start + C.finish) / 2 = Real.pi / 2
    · exact ⟨(3 * C.start + C.finish) / 4, by linarith, by linarith, fun e => by linarith⟩
    · exact ⟨_, by linarith, by linarith, h⟩
  obtain ⟨R, hR⟩ := exists_rayIn C h₁ h₂ hn
  obtain ⟨v, hv⟩ := exists_round (apexComplex C + (R : ℂ) * dirVec φ)
  exact ⟨_, hR R le_rfl v hv⟩

end Cones

section Strings

variable (flux : Bool)

/-- The string operator of a ray. -/
noncomputable def stringOp (r : Ray) : ToricSpace →L[ℂ] ToricSpace := shift (chargeString flux r)

/-- String operators are involutions. -/
theorem stringOp_mul_self (r : Ray) : stringOp flux r * stringOp flux r = 1 :=
  shift_mul_self (chargeString_sameKind flux r r)

/-- String operators are self-adjoint. -/
theorem star_stringOp (r : Ray) : star (stringOp flux r) = stringOp flux r :=
  star_shift_eq (chargeString_sameKind flux r r)

/-- String operators are unitary. -/
theorem stringOp_mem_unitary (r : Ray) :
    stringOp flux r ∈ unitary (ToricSpace →L[ℂ] ToricSpace) := by
  rw [Unitary.mem_iff, star_stringOp, stringOp_mul_self]
  exact ⟨rfl, rfl⟩

/-- A string commutes with the products over a set that misses its tube. -/
theorem commute_stringOp_localPaulis {r : Ray} {S : Set (ℤ × ℤ)} (h : ∀ p ∈ S, ¬r.InTube p)
    {P : Pauli Qubit} (hP : P ∈ localPaulis S) : Commute (stringOp flux r) (shift P) :=
  commute_shift (pairing_localPaulis
    (fun q hq => pairing_chargeString_eq_zero flux r q (h _ hq)) P hP)

/-- A string commutes with the von Neumann algebra of a set that misses its tube. -/
theorem commute_stringOp_region {r : Ray} {S : Set (ℤ × ℤ)} (h : ∀ p ∈ S, ¬r.InTube p)
    {x : ToricSpace →L[ℂ] ToricSpace} (hx : x ∈ toricRegion S) : Commute (stringOp flux r) x :=
  commute_region (fun _ hP => commute_stringOp_localPaulis flux h hP) hx

/-- Two strings of one kind in a cone make an element of its algebra. -/
theorem stringOp_mul_mem_region {G : Cone south} {r r' : Ray} (hr : RayIn G r)
    (hr' : RayIn G r') : stringOp flux r * stringOp flux r' ∈ toricRegion (conePoints G) := by
  refine mem_region fun y hy => ?_
  have hsum : Commute y (shift (chargeString flux r + chargeString flux r')) :=
    commute_shift_of_approx fun F => by
      obtain ⟨P, hP, h1, h2⟩ := exists_local_approx flux G hr hr' F
      exact ⟨P, hy P hP, h1, h2⟩
  rw [stringOp, stringOp, shift_mul]
  exact hsum.smul_right _

/-- Two strings of one kind make an element of the auxiliary algebra. -/
theorem stringOp_mul_mem_aux {C C' : Cone south} {r r' : Ray} (hr : RayIn C r)
    (hr' : RayIn C' r') : stringOp flux r * stringOp flux r' ∈ toricAux := by
  obtain ⟨G, hG, hG'⟩ := exists_rayIn_both hr hr'
  exact mem_auxiliaryAlgebra_of_cone isQuasiLocal_toric toricRep G
    (stringOp_mul_mem_region flux hG hG')

/-- The conjugation by a string. -/
noncomputable def stringConj (r : Ray) :
    (ToricSpace →L[ℂ] ToricSpace) →⋆ₐ[ℂ] (ToricSpace →L[ℂ] ToricSpace) :=
  (Unitary.conjStarAlgAut ℂ _ (⟨stringOp flux r, stringOp_mem_unitary flux r⟩ :
    unitary (ToricSpace →L[ℂ] ToricSpace))).toStarAlgHom

/-- Its values. -/
theorem stringConj_apply (r : Ray) (x : ToricSpace →L[ℂ] ToricSpace) :
    stringConj flux r x = stringOp flux r * x * stringOp flux r := by
  change stringOp flux r * x * star (stringOp flux r) = _
  rw [star_stringOp]

variable {C₀ : Cone south} {r : Ray}

/-- Where a second string of the kind commutes, the conjugation is by a product of two. -/
theorem stringConj_eq_pair {c : Ray} {x : ToricSpace →L[ℂ] ToricSpace}
    (hx : Commute (stringOp flux c) x) :
    stringConj flux r x =
      stringOp flux r * stringOp flux c * x * star (stringOp flux r * stringOp flux c) := by
  rw [stringConj_apply, star_mul, star_stringOp, star_stringOp, mul_assoc (stringOp flux r) _ x,
    hx.eq, ← mul_assoc (stringOp flux r) x, mul_assoc _ (stringOp flux c) (_ * _),
    ← mul_assoc (stringOp flux c), stringOp_mul_self, one_mul]

/-- The conjugation preserves the auxiliary algebra. -/
theorem stringConj_mem_aux (hr : RayIn C₀ r) {x : ToricSpace →L[ℂ] ToricSpace}
    (hx : x ∈ toricAux) : stringConj flux r x ∈ toricAux := by
  have hle : toricAux ≤ toricAux.comap (stringConj flux r) := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) ?_
    · refine Set.iUnion_subset fun D z hz => ?_
      obtain ⟨C, hDC⟩ := D.exists_disjoint
      obtain ⟨c, hc⟩ := exists_rayIn_any C
      have hcomm : Commute (stringOp flux c) z :=
        commute_stringOp_region flux (S := conePoints D) (fun p hp hpc =>
          Set.disjoint_left.1 hDC
            ((mem_sites_iff D (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 hp)
            ((mem_sites_iff C (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 (hc.inCone p hpc))) hz
      change stringConj flux r z ∈ toricAux
      rw [stringConj_eq_pair flux hcomm]
      exact mul_mem (mul_mem (stringOp_mul_mem_aux flux hr hc)
        (mem_auxiliaryAlgebra_of_cone isQuasiLocal_toric toricRep D hz))
        (star_mem (stringOp_mul_mem_aux flux hr hc))
    · change IsClosed (stringConj flux r ⁻¹' (toricAux : Set (ToricSpace →L[ℂ] ToricSpace)))
      refine (StarSubalgebra.isClosed_topologicalClosure _).preimage ?_
      simp only [funext (stringConj_apply flux r)]
      fun_prop
  exact hle hx

/-- **The sector of a ray**: the conjugation by its string. -/
noncomputable def stringSector (hr : RayIn C₀ r) : toricAux →⋆ₐ[ℂ] toricAux :=
  ((stringConj flux r).comp toricAux.subtype).codRestrict toricAux
    fun x => stringConj_mem_aux flux hr x.2

/-- Its values. -/
theorem stringSector_apply (hr : RayIn C₀ r) (x : toricAux) :
    (stringSector flux hr x : ToricSpace →L[ℂ] ToricSpace) =
      stringOp flux r * x * stringOp flux r :=
  stringConj_apply flux r x

/-- Twice the sector is the identity. -/
theorem stringSector_stringSector (hr : RayIn C₀ r) (x : toricAux) :
    stringSector flux hr (stringSector flux hr x) = x := by
  apply Subtype.ext
  rw [stringSector_apply, stringSector_apply, ← mul_assoc, ← mul_assoc, stringOp_mul_self,
    one_mul, mul_assoc, stringOp_mul_self, mul_one]

/-- The unitary that moves the string to another ray. -/
noncomputable def stringTransporter (hr : RayIn C₀ r) {C : Cone south} {c : Ray}
    (hc : RayIn C c) : toricAux :=
  ⟨stringOp flux c * stringOp flux r, stringOp_mul_mem_aux flux hc hr⟩

/-- The transporters are unitary. -/
theorem stringTransporter_mem_unitary (hr : RayIn C₀ r) {C : Cone south} {c : Ray}
    (hc : RayIn C c) : stringTransporter flux hr hc ∈ unitary toricAux := by
  have h : stringOp flux c * stringOp flux r ∈ unitary (ToricSpace →L[ℂ] ToricSpace) :=
    mul_mem (stringOp_mem_unitary flux c) (stringOp_mem_unitary flux r)
  exact Unitary.mem_iff.2 ⟨Subtype.ext (Unitary.star_mul_self_of_mem h),
    Subtype.ext (Unitary.mul_star_self_of_mem h)⟩

/-- **They transport.** -/
theorem isTransporter_stringTransporter (hr : RayIn C₀ r) {C : Cone south} {c : Ray}
    (hc : RayIn C c) : IsTransporter isQuasiLocal_toric toricRep (stringSector flux hr) C
      (stringTransporter flux hr hc) := by
  have key : ∀ x : toricAux, Commute (stringOp flux c) (x : ToricSpace →L[ℂ] ToricSpace) →
      stringTransporter flux hr hc * stringSector flux hr x =
        x * stringTransporter flux hr hc := by
    intro x hx
    apply Subtype.ext
    change stringOp flux c * stringOp flux r * (stringSector flux hr x : ToricSpace →L[ℂ] _) =
      (x : ToricSpace →L[ℂ] ToricSpace) * (stringOp flux c * stringOp flux r)
    rw [stringSector_apply, ← mul_assoc, ← mul_assoc, mul_assoc (stringOp flux c),
      stringOp_mul_self, mul_one, hx.eq, mul_assoc]
  refine ⟨stringTransporter_mem_unitary flux hr hc, fun x a ha hx => key x ?_,
    fun C' hd x hx => key x ?_⟩
  · rw [hx]
    exact commute_apply (S := (conePoints C)ᶜ) (fun P hP =>
      commute_stringOp_localPaulis (S := (conePoints C)ᶜ) flux
        (fun p hp ht => hp (hc.inCone p ht)) hP) ha
  · exact commute_stringOp_region flux (S := conePoints C') (fun p hp ht =>
      Set.disjoint_left.1 hd
        ((mem_sites_iff C' (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 hp)
        ((mem_sites_iff C (Sum.inl (Sum.inl ((p.1, p.2, 0), 0)))).2 (hc.inCone p ht))) hx

/-- One transports to the cone of the ray. -/
theorem isTransporter_one_stringSector (hr : RayIn C₀ r) :
    IsTransporter isQuasiLocal_toric toricRep (stringSector flux hr) C₀ 1 := by
  have h := isTransporter_stringTransporter flux hr hr
  rwa [show stringTransporter flux hr hr = 1 from Subtype.ext (stringOp_mul_self flux r)] at h

/-- **The conjugations by strings are sectors.** -/
theorem isSector_stringSector (hr : RayIn C₀ r) :
    IsSector isQuasiLocal_toric toricRep (stringSector flux hr) :=
  ⟨⟨C₀, isTransporter_one_stringSector flux hr⟩, fun C =>
    ⟨_, isTransporter_stringTransporter flux hr (exists_rayIn_any C).choose_spec⟩⟩

/-- **The sectors are charged**: no intertwiner joins the identity to one of them. -/
theorem intertwiner_id_stringSector_eq_zero (hr : RayIn C₀ r) {t : toricAux}
    (h : IsIntertwiner isQuasiLocal_toric toricRep (StarAlgHom.id ℂ _) (stringSector flux hr) t) :
    t = 0 := by
  set T : ToricSpace →L[ℂ] ToricSpace := (t : ToricSpace →L[ℂ] ToricSpace) with hT
  have hWt : ∀ P ∈ localPaulis Set.univ, Commute (stringOp flux r * T) (shift P) := fun P hP => by
    have e : T * shift P = stringOp flux r * shift P * stringOp flux r * T := by
      have := congrArg Subtype.val (h ⟨_, shift_mem_aux hP⟩)
      simpa only [MulMemClass.coe_mul, StarAlgHom.coe_id, id_eq, stringSector_apply] using this
    change stringOp flux r * T * shift P = shift P * (stringOp flux r * T)
    rw [mul_assoc, e, ← mul_assoc, ← mul_assoc, ← mul_assoc, stringOp_mul_self, one_mul, mul_assoc]
  have hpar : Commute (shift (totalParity flux)) T := commute_aux (fun P hP => commute_shift
    (pairing_localPaulis (fun q _ => pairing_totalParity_gen flux q) P hP)) t.2
  refine Subtype.ext (Quantum.Lattice.clm_ext_single fun σ τ => ?_)
  change coeff T σ τ = coeff (0 : ToricSpace →L[ℂ] ToricSpace) σ τ
  rw [show coeff (0 : ToricSpace →L[ℂ] ToricSpace) σ τ = 0 from rfl]
  by_contra hne
  have hpar' := (commute_shift_iff T (totalParity flux)).1 hpar.symm σ τ
  simp only [totalParity, add_zero] at hpar'
  set a := (chargeString flux r).1 with ha
  have hW : coeff (stringOp flux r * T) (σ + a) τ ≠ 0 := by
    change signOf ((chargeString flux r).2 (σ + a + a)) * coeff T (σ + a + a) τ ≠ 0
    rw [bits_add_cancel]
    refine mul_ne_zero (fun h0 => ?_) hne
    simpa [h0] using signOf_mul_self ((chargeString flux r).2 σ)
  have hστ : σ + a = τ := by
    ext k
    have e := (commute_shift_iff _ (((0 : Bits Qubit), coordinate k) : Pauli Qubit)).1
      (hWt _ (coordinate_mem k fun _ _ _ => trivial)) (σ + a) τ
    simp only [add_zero] at e
    have hs : signOf (coordinate k (σ + a) + coordinate k τ) = 1 :=
      mul_right_cancel₀ hW (e.symm.trans (one_mul _).symm)
    rcases eq_zero_or_one (coordinate k (σ + a) + coordinate k τ) with h0 | h1
    · exact CharTwo.add_eq_zero.1 h0
    · rw [h1, signOf_one] at hs
      norm_num at hs
  have hodd : (totalParity flux).2 σ + (totalParity flux).2 τ = 1 := by
    rw [← hστ, map_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, ha,
      totalParity_chargeString]
  simp only [totalParity] at hodd
  rw [hodd, signOf_one, neg_one_mul] at hpar'
  exact hne (self_eq_neg.1 hpar')

end Strings

end FurtherTheory.WalkerWangExchange
