import Canon.Lemmas.FurtherTheory.KRSSInvariance.LastCrossing
import Canon.Lemmas.FurtherTheory.KRSSInvariance.Retract

/-!
# Reduced block homology of a crossing with the last variable

The twisted direct sums of `Q[y]` and the middle term of a crossing of the last strand with an
old one retract, on Hochschild classes outside a block, onto the classes of `Q`.

## Main results

* `FurtherTheory.IsLastCrossing.nonempty_equiv_pos`: the twisting map is `f`.
* `FurtherTheory.IsLastCrossing.nonempty_equiv_neg`: the twisting map is `g`.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers FoamCat

variable {k : Type} [CommRing k] {n r : ℕ}

/-- A sign is its own inverse. -/
theorem negOnePow_mul_self_cast (q : ℤ) :
    (((q.negOnePow : ℤˣ) : ℤ) : k) * (((q.negOnePow : ℤˣ) : ℤ) : k) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

/-- The sign `(-1)^q` as a unit of the ground ring. -/
def signUnit (k : Type) [CommRing k] (q : ℤ) : kˣ :=
  Units.map (Int.castRingHom k).toMonoidHom q.negOnePow

/-- A sign squares to one. -/
theorem signUnit_mul_self (q : ℤ) : (signUnit k q : k) * (signUnit k q : k) = 1 :=
  negOnePow_mul_self_cast q

section Maps

variable (Q : BimoduleComplex k n) {A : Module.End k Q.carrier} (hA : A ∈ Q.biCentralizer)
  (hr : r ≤ n) (p q : ℤ)

/-- The operator of the new variable vanishes on cochains with values in `Q[y]`. -/
theorem extend_lastTheta_eq_zero (φ : Q.extend.restrict.KoszulCochains (outsideBlock n r)) :
    lastTheta Q.extend φ = 0 :=
  funext fun J => extend_theta_last_apply Q (φ J)

/-- The constant polynomials as a cochain without values on the sets with the last variable. -/
def constCochain :
    Q.KoszulCochains (outsideBlock n r) →ₗ[k]
      (Q.extend.shift p q).KoszulCochains (outsideBlock (n + 1) r) :=
  LinearMap.pi fun I =>
    if Fin.last n ∈ I.1 then 0 else constVar Q ∘ₗ LinearMap.proj (oldPart r I)

/-- A constant cochain vanishes on the sets with the last variable. -/
theorem constCochain_apply_of_mem (v : Q.KoszulCochains (outsideBlock n r))
    {I : {I : Finset (Fin (n + 1)) // I ⊆ outsideBlock (n + 1) r}} (hI : Fin.last n ∈ I.1) :
    constCochain Q p q v I = 0 := by
  rw [constCochain, LinearMap.pi_apply, if_pos hI]
  rfl

/-- On a set without the last variable a constant cochain takes the given value as a constant. -/
theorem constCochain_apply_of_notMem (v : Q.KoszulCochains (outsideBlock n r))
    {I : {I : Finset (Fin (n + 1)) // I ⊆ outsideBlock (n + 1) r}} (hI : Fin.last n ∉ I.1) :
    constCochain Q p q v I = constVar Q (v (oldPart r I)) := by
  rw [constCochain, LinearMap.pi_apply, if_neg hI]
  rfl

/-- A constant cochain is the join of the given values as constants with zero. -/
theorem constCochain_eq (v : Q.KoszulCochains (outsideBlock n r)) :
    constCochain Q p q v = joinParts Q.extend (mapC r Q Q.extend.restrict (constVar Q) v) 0 := by
  funext I
  by_cases hI : Fin.last n ∈ I.1
  · exact (constCochain_apply_of_mem Q p q v hI).trans (if_pos hI).symm
  · exact (constCochain_apply_of_notMem Q p q v hI).trans (if_neg hI).symm

include hr in
/-- Constant cochains commute with the Koszul differentials. -/
theorem constCochain_koszulOn (v : Q.KoszulCochains (outsideBlock n r)) :
    constCochain Q p q (Q.koszulOn (outsideBlock n r) v) =
      (Q.extend.shift p q).koszulOn _ (constCochain Q p q v) := by
  rw [constCochain_eq, constCochain_eq]
  refine ext_parts Q.extend hr ?_ ?_
  · refine (restPart_joinParts Q.extend _ _).trans (Eq.trans ?_
      (restPart_koszulOn Q.extend hr (joinParts Q.extend _ _)).symm)
    rw [restPart_joinParts]
    exact componentwiseHom_koszulOn _ (single_zero_mem_biHom Q) v
  · refine (lastPart_joinParts Q.extend hr _ _).trans (Eq.trans ?_
      (lastPart_koszulOn Q.extend hr (joinParts Q.extend _ _)).symm)
    rw [lastPart_joinParts, restPart_joinParts, extend_lastTheta_eq_zero, map_zero, map_zero,
      add_zero]

/-- The constants, on classes. -/
def constClass :
    Q.HochschildTotal (outsideBlock n r) →ₗ[k]
      (Q.extend.shift p q).HochschildTotal (outsideBlock (n + 1) r) :=
  classMap (constCochain Q p q) (constCochain_koszulOn Q hr p q)

variable (A) in
/-- The values at `A` on the sets with the last variable, as cochains. -/
def evalLastCochain :
    (Q.extend.shift p q).KoszulCochains (outsideBlock (n + 1) r) →ₗ[k]
      Q.KoszulCochains (outsideBlock n r) :=
  mapC r Q.extend.restrict Q (evalVar A) ∘ₗ lastPart Q.extend hr

include hA in
/-- Evaluating the last part at `A` commutes with the Koszul differentials. -/
theorem evalLastCochain_koszulOn
    (φ : (Q.extend.shift p q).KoszulCochains (outsideBlock (n + 1) r)) :
    evalLastCochain Q A hr p q ((Q.extend.shift p q).koszulOn _ φ) =
      Q.koszulOn _ (evalLastCochain Q A hr p q φ) := by
  refine (congrArg (mapC r Q.extend.restrict Q (evalVar A))
    (lastPart_koszulOn Q.extend hr φ)).trans ?_
  rw [extend_lastTheta_eq_zero, map_zero, add_zero]
  exact componentwiseHom_koszulOn _ (evalVar_mem_biHom Q hA) _

/-- The values at `A` on the sets with the last variable, on classes. -/
def evalLastClass :
    (Q.extend.shift p q).HochschildTotal (outsideBlock (n + 1) r) →ₗ[k]
      Q.HochschildTotal (outsideBlock n r) :=
  classMap (evalLastCochain Q A hr p q) (evalLastCochain_koszulOn Q hA hr p q)

variable (A) in
/-- The divided differences at `A`, as cochains. -/
def divDiffCochain :
    (Q.extend.shift p q).KoszulCochains (outsideBlock (n + 1) r) →ₗ[k]
      (Q.extend.shift p q).KoszulCochains (outsideBlock (n + 1) r) :=
  LinearMap.compLeft (divDiff A) _

include hA hr in
/-- Divided differences at `A` commute with the Koszul differentials. -/
theorem divDiffCochain_koszulOn
    (φ : (Q.extend.shift p q).KoszulCochains (outsideBlock (n + 1) r)) :
    divDiffCochain Q A p q ((Q.extend.shift p q).koszulOn _ φ) =
      (Q.extend.shift p q).koszulOn _ (divDiffCochain Q A p q φ) := by
  refine ext_parts Q.extend hr ?_ ?_
  · refine Eq.trans ?_ (restPart_koszulOn Q.extend hr (divDiffCochain Q A p q φ)).symm
    refine (congrArg (mapC r Q.extend.restrict Q.extend.restrict (divDiff A))
      (restPart_koszulOn Q.extend hr φ)).trans ?_
    exact componentwiseHom_koszulOn _ (divDiff_mem_biHom Q hA) _
  · refine Eq.trans ?_ (lastPart_koszulOn Q.extend hr (divDiffCochain Q A p q φ)).symm
    refine (congrArg (mapC r Q.extend.restrict Q.extend.restrict (divDiff A))
      (lastPart_koszulOn Q.extend hr φ)).trans ?_
    rw [extend_lastTheta_eq_zero, extend_lastTheta_eq_zero, map_zero, add_zero, add_zero]
    exact componentwiseHom_koszulOn _ (divDiff_mem_biHom Q hA) _

/-- The divided differences at `A`, on classes. -/
def divDiffClass :
    (Q.extend.shift p q).HochschildTotal (outsideBlock (n + 1) r) →ₗ[k]
      (Q.extend.shift p q).HochschildTotal (outsideBlock (n + 1) r) :=
  classMap (divDiffCochain Q A p q) (divDiffCochain_koszulOn Q hA hr p q)

section Operators

variable (GW : (Q.extend.shift p q).biCentralizer) (GQ : Q.biCentralizer) (c : k) (hc : c * c = 1)
  (hG : ∀ u : ℕ →₀ Q.carrier, GW.1 u = c • Finsupp.mapRange.linearMap GQ.1 u)

include hG in
/-- Constant classes intertwine corresponding operators up to their sign. -/
theorem constClass_hochschildEnd (v : Q.HochschildTotal (outsideBlock n r)) :
    (Q.extend.shift p q).hochschildEnd _ GW (constClass Q hr p q v) =
      c • constClass Q hr p q (Q.hochschildEnd _ GQ v) := by
  refine classMap_hochschildEnd _ _ GQ GW c (fun φ => funext fun I => ?_) v
  show GW.1 (constCochain Q p q φ I) = c • constCochain Q p q (fun J => GQ.1 (φ J)) I
  by_cases hI : Fin.last n ∈ I.1
  · rw [constCochain_apply_of_mem Q p q _ hI, constCochain_apply_of_mem Q p q _ hI]
    exact (map_zero GW.1).trans (smul_zero c).symm
  · rw [constCochain_apply_of_notMem Q p q _ hI, constCochain_apply_of_notMem Q p q _ hI]
    exact (hG _).trans (congrArg (c • ·) (Finsupp.mapRange_single (hf := map_zero GQ.1)))

include hc hG in
/-- Evaluation at `A` intertwines corresponding operators up to their sign. -/
theorem evalLastClass_hochschildEnd (hGA : ∀ v, A (GQ.1 v) = GQ.1 (A v))
    (z : (Q.extend.shift p q).HochschildTotal (outsideBlock (n + 1) r)) :
    Q.hochschildEnd _ GQ (evalLastClass Q hA hr p q z) =
      c • evalLastClass Q hA hr p q ((Q.extend.shift p q).hochschildEnd _ GW z) := by
  refine classMap_hochschildEnd _ _ GW GQ c (fun φ => funext fun J => ?_) z
  show GQ.1 (evalVar A (φ (lastIdx hr J))) = c • evalVar A (GW.1 (φ (lastIdx hr J)))
  have aux : ∀ u : ℕ →₀ Q.carrier,
      GQ.1 (evalVar A u) = c • evalVar A (c • Finsupp.mapRange.linearMap GQ.1 u) := fun u => by
    rw [map_smul, smul_smul, hc, one_smul, evalVar_mapRange fun v => (hGA v).symm]
  exact (aux _).trans (congrArg (fun x => c • evalVar A x) (hG _).symm)

include hG in
/-- Divided differences at `A` commute on classes with operators that act on coefficients and
commute with `A`. -/
theorem divDiffClass_hochschildEnd (hGA : ∀ v, A (GQ.1 v) = GQ.1 (A v))
    (z : (Q.extend.shift p q).HochschildTotal (outsideBlock (n + 1) r)) :
    divDiffClass Q hA hr p q ((Q.extend.shift p q).hochschildEnd _ GW z) =
      (Q.extend.shift p q).hochschildEnd _ GW (divDiffClass Q hA hr p q z) := by
  refine ((classMap_hochschildEnd (divDiffCochain Q A p q)
    (divDiffCochain_koszulOn Q hA hr p q) GW GW 1 (fun φ => funext fun I => ?_) z).trans
      (one_smul k _)).symm
  show GW.1 (divDiff A (φ I)) = (1 : k) • divDiff A (GW.1 (φ I))
  rw [one_smul]
  refine (hG _).trans (Eq.trans ?_ (congrArg (divDiff A) (hG _)).symm)
  rw [map_smul]
  exact congrArg (c • ·) (divDiff_mapRange (fun v => (hGA v).symm) _).symm

end Operators

include hr in
/-- Constant classes keep the degree, up to the shift. -/
theorem constClass_mem {a j b : ℤ} {v : Q.HochschildTotal (outsideBlock n r)}
    (hv : v ∈ Q.hochschildPiece (outsideBlock n r) a j b) :
    constClass Q hr p q v ∈
      (Q.extend.shift p q).hochschildPiece (outsideBlock (n + 1) r) (a + p) j (b + q) := by
  obtain ⟨v, hv', rfl⟩ := hv
  refine ⟨⟨constCochain Q p q v.1, by
    rw [LinearMap.mem_ker, ← constCochain_koszulOn Q hr, LinearMap.mem_ker.mp v.2, map_zero]⟩,
    (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩
  show constCochain Q p q v.1 I ∈ _ ∧ (_ → constCochain Q p q v.1 I = 0)
  by_cases hI : Fin.last n ∈ I.1
  · rw [constCochain_apply_of_mem Q p q _ hI]
    exact ⟨zero_mem _, fun _ => rfl⟩
  · rw [constCochain_apply_of_notMem Q p q _ hI]
    obtain ⟨h₁, h₂⟩ := (mem_koszulPiece _ _).mp hv' (oldPart r I)
    refine ⟨?_, fun hne => ?_⟩
    · show Finsupp.single 0 (v.1 (oldPart r I)) ∈
        Q.extendPiece (a + p + 2 * j - p) (b + q - q)
      have h := Q.single_mem_extendPiece 0 h₁
      rwa [Nat.cast_zero, mul_zero, add_zero, show a + 2 * j = a + p + 2 * j - p by ring,
        ← add_sub_cancel_right b q] at h
    · have hcard : (oldPart r I).1.card = I.1.card := by
        refine Finset.card_bij (fun l _ => l.castSucc)
          (fun l hl => (Finset.mem_preimage (hf := (Fin.castSucc_injective n).injOn)).mp hl)
          (fun _ _ _ _ h => Fin.castSucc_injective n h) fun i hi => ?_
        obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr fun h : i = Fin.last n => hI (h ▸ hi)
        exact ⟨l, (Finset.mem_preimage (hf := (Fin.castSucc_injective n).injOn)).mpr hi, rfl⟩
      exact (congrArg (constVar Q) (h₂ (by rw [hcard]; exact hne))).trans (map_zero _)

/-- Evaluation at `A` lowers the Hochschild degree by one and raises the internal degree by two, up
to the shift. -/
theorem evalLastClass_mem (hA₂ : ∀ a b v, v ∈ Q.piece a b → A v ∈ Q.piece (a + 2) b) {a j b : ℤ}
    {z : (Q.extend.shift p q).HochschildTotal (outsideBlock (n + 1) r)}
    (hz : z ∈ (Q.extend.shift p q).hochschildPiece (outsideBlock (n + 1) r) a j b) :
    evalLastClass Q hA hr p q z ∈
      Q.hochschildPiece (outsideBlock n r) (a - p + 2) (j - 1) (b - q) := by
  obtain ⟨φ, hφ, rfl⟩ := hz
  refine ⟨⟨evalLastCochain Q A hr p q φ.1, by
    rw [LinearMap.mem_ker, ← evalLastCochain_koszulOn Q hA hr, LinearMap.mem_ker.mp φ.2,
      map_zero]⟩, (mem_koszulPiece _ _).mpr fun J => ?_, rfl⟩
  obtain ⟨h₁, h₂⟩ := (mem_koszulPiece _ _).mp hφ (lastIdx hr J)
  refine ⟨?_, fun hne => ?_⟩
  · show evalVar A (φ.1 (lastIdx hr J)) ∈ Q.piece (a - p + 2 + 2 * (j - 1)) (b - q)
    refine Q.evalVar_mem_piece hA₂ ?_
    change φ.1 (lastIdx hr J) ∈ Q.extendPiece (a + 2 * j - p) (b - q) at h₁
    rwa [show a - p + 2 + 2 * (j - 1) = a + 2 * j - p by ring]
  · refine (congrArg (evalVar A) (h₂ ?_)).trans (map_zero _)
    have hcard : ((lastIdx hr J).1.card : ℤ) = (J.1.card : ℤ) + 1 := by
      rw [lastIdx, Finset.card_insert_of_notMem (last_notMem_restIdx J)]
      simp [restIdx]
    rw [hcard]
    omega

end Maps

section Equivs

/-- The operators of the variables of the block on the three complexes correspond. -/
theorem extend_shift_theta (Q : BimoduleComplex k n) (p q : ℤ) (i : Fin n)
    (u : ℕ →₀ Q.carrier) :
    (Q.extend.shift p q).theta i.castSucc u = (1 : k) • Finsupp.mapRange.linearMap (Q.theta i) u :=
  (extend_theta_castSucc_apply Q i u).trans (one_smul k _).symm

/-- An old variable acts from the left on the shifted `Q[y]` through the coefficients. -/
theorem extend_shift_xl (Q : BimoduleComplex k n) (p q : ℤ) (i : Fin n) (u : ℕ →₀ Q.carrier) :
    (Q.extend.shift p q).xl i.castSucc u = (1 : k) • Finsupp.mapRange.linearMap (Q.xl i) u :=
  (LinearMap.congr_fun (Q.extend_xl_castSucc i) u).trans (one_smul k _).symm

/-- The differential of the shifted `Q[y]` is that of the coefficients with the sign of the shift.
 -/
theorem extend_shift_d (Q : BimoduleComplex k n) (p q : ℤ) (u : ℕ →₀ Q.carrier) :
    (Q.extend.shift p q).d u = (signUnit k q : k) • Finsupp.mapRange.linearMap Q.d u :=
  rfl

variable {U : BimoduleComplex k (n + 1)} {Q : BimoduleComplex k n} {p q : ℤ}
  {A : Module.End k Q.carrier}

/-- A map that anticommutes with the differentials does so on classes. -/
theorem hochschildHom_d_of_anti {M N : BimoduleComplex k (n + 1)} (f : biHom M N)
    (hf : ∀ m, f.1 (M.d m) + N.d (f.1 m) = 0) (S : Finset (Fin (n + 1)))
    (z : M.HochschildTotal S) :
    hochschildHom S M N f (M.hochschildDifferential S z) =
      -N.hochschildDifferential S (hochschildHom S M N f z) := by
  have h := hochschildHom_hochschildEnd S f ⟨M.d, d_mem_biCentralizer M⟩
    (-⟨N.d, d_mem_biCentralizer N⟩) (fun m => eq_neg_of_add_eq_zero_left (hf m)) z
  rw [map_neg] at h
  exact h

/-- **A positive crossing with the last variable.** -/
theorem IsLastCrossing.nonempty_equiv_pos (φ : TwistMap U (Q.extend.shift p q))
    {g : Q.extend.carrier →ₗ[k] U.carrier} (h : IsLastCrossing U Q φ.toFun g A) (hr1 : 1 ≤ r)
    (hr : r ≤ n) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (twist U (Q.extend.shift p q) φ) r a j b ≃ₗ[k]
      ReducedBlockHomology Q r (a - p) j (b - q)) := by
  let W := Q.extend.shift p q
  let S := outsideBlock (n + 1) r
  let T := outsideBlock n r
  let D := hochschildHom S U W ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩
  let s : Q.HochschildTotal T →ₗ[k] W.HochschildTotal S := constClass Q hr p q
  let Λ : (U.HochschildTotal S × Q.HochschildTotal T) →ₗ[k] W.HochschildTotal S := D.coprod s
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, v⟩ hxv
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨ψ, hψ⟩ := (mk_eq_zero_iff (M := W) _).mp hxv
    obtain ⟨hx, hv⟩ := h.exists_eq_of_add_const hr x.1 (LinearMap.mem_ker.mp x.2) v.1 ψ
      (hψ.trans (congrArg (mapS r U Q.extend φ.toFun x.1 + ·) (constCochain_eq Q p q v.1)))
    exact Prod.ext ((mk_eq_zero_iff _).mpr hx) ((mk_eq_zero_iff _).mpr hv)
  have hsurj : Function.Surjective Λ := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨φ₁, hφ₁, v₀, hv₀, heq⟩ := h.exists_add_const hr y.1 (LinearMap.mem_ker.mp y.2)
    refine ⟨(Submodule.Quotient.mk ⟨φ₁, LinearMap.mem_ker.mpr hφ₁⟩,
      Submodule.Quotient.mk ⟨v₀, LinearMap.mem_ker.mpr hv₀⟩), ?_⟩
    exact congrArg Submodule.Quotient.mk (Subtype.ext
      ((congrArg (mapS r U Q.extend φ.toFun φ₁ + ·) (constCochain_eq Q p q v₀)).trans heq))
  have hint : ∀ (GW : W.biCentralizer) (GQ : Q.biCentralizer),
      (∀ u : ℕ →₀ Q.carrier, GW.1 u = (1 : k) • Finsupp.mapRange.linearMap GQ.1 u) →
      ∀ v, s (Q.hochschildEnd T GQ v) = W.hochschildEnd S GW (s v) := fun GW GQ hG v => by
    rw [constClass_hochschildEnd Q hr p q GW GQ 1 hG v, one_smul]
  refine nonempty_reducedBlockHomology_twist_equiv_of_complement φ hr1 (by omega) hr s
    ⟨hinj, hsurj⟩ ⟨fun i i' hii _ z => ?_, fun i i' hi hi' z => ?_⟩ (signUnit k q)
    (signUnit_mul_self q)
    (constClass_hochschildEnd Q hr p q ⟨W.d, d_mem_biCentralizer W⟩ ⟨Q.d, d_mem_biCentralizer Q⟩ _
      (extend_shift_d Q p q))
    (fun a j b z hz => constClass_mem Q hr p q hz) a j b
  · obtain rfl : i' = i.castSucc := Fin.ext hii.symm
    exact hint _ ⟨Q.theta i, Q.theta_mem_biCentralizer i⟩ (extend_shift_theta Q p q i) z
  · obtain rfl : i' = i.castSucc := Fin.ext (hi'.trans hi.symm)
    exact hint _ ⟨Q.xl i, xl_mem_biCentralizer Q i⟩ (extend_shift_xl Q p q i) z

/-- **A negative crossing with the last variable.** -/
theorem IsLastCrossing.nonempty_equiv_neg (φ : TwistMap (Q.extend.shift p q) U)
    {f : U.carrier →ₗ[k] (Q.extend.shift p q).carrier} (h : IsLastCrossing U Q f φ.toFun A)
    {c e : ℤ}
    (hf : IsBimodHom U (Q.extend.shift p q) c e f)
    (hfd : ∀ u, f (U.d u) + (Q.extend.shift p q).d (f u) = 0) (hr1 : 1 ≤ r)
    (hr : r ≤ n) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology (twist (Q.extend.shift p q) U φ) r a j b ≃ₗ[k]
      ReducedBlockHomology Q r (a + (c - p + 2)) (j + -1) (b + (e - q))) := by
  let W := Q.extend.shift p q
  let S := outsideBlock (n + 1) r
  let T := outsideBlock n r
  let D := hochschildHom S W U ⟨φ.toFun, φ.isBimodHom.mem_biHom⟩
  let Hf := hochschildHom S U W ⟨f, hf.mem_biHom⟩
  let R := divDiffClass Q h.A_mem hr p q ∘ₗ Hf
  let P := evalLastClass Q h.A_mem hr p q ∘ₗ Hf
  have hRD : ∀ x, R (D x) = x := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => h.divDiff_f_g _))
  have hPD : ∀ x, P (D x) = 0 := fun x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (mk_eq_zero_iff _).mpr ⟨0, (map_zero _).trans
      (funext fun J => (h.evalVar_f_g _).symm)⟩
  let Λ : U.HochschildTotal S →ₗ[k] W.HochschildTotal S × Q.HochschildTotal T := R.prod P
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨⟨y, hyc⟩, rfl⟩ := Submodule.mkQ_surjective _ y
    obtain ⟨ψ, hψ⟩ := (mk_eq_zero_iff (M := W) _).mp (congrArg Prod.fst hy)
    obtain ⟨w, hw⟩ := (mk_eq_zero_iff _).mp (congrArg Prod.snd hy)
    refine (mk_eq_zero_iff _).mpr (h.exists_eq_of_divDiff hr y (LinearMap.mem_ker.mp hyc) ψ
      ((congrArg (restPart Q.extend r) hψ).symm.trans (restPart_koszulOn Q.extend hr ψ))
      ((congrArg (lastPart Q.extend hr) hψ).symm.trans
        ((lastPart_koszulOn Q.extend hr ψ).trans ?_)) w hw)
    rw [extend_lastTheta_eq_zero, map_zero, add_zero]
  have hsurj : Function.Surjective Λ := by
    rintro ⟨x, v⟩
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
    obtain ⟨φ₀, hφ₀, hl₀⟩ := h.exists_lift hr (mapC r Q Q.extend.restrict (constVar Q) v.1) (by
      rw [← componentwiseHom_koszulOn _ (single_zero_mem_biHom Q), LinearMap.mem_ker.mp v.2,
        map_zero])
    let u₀ : U.HochschildTotal S := Submodule.Quotient.mk ⟨φ₀, LinearMap.mem_ker.mpr hφ₀⟩
    have hu₀ : P u₀ = Submodule.Quotient.mk v := by
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      show mapC r Q.extend.restrict Q (evalVar A)
        (mapC r U.restrict Q.extend.restrict f (lastPart U hr φ₀)) = v.1
      rw [hl₀]
      exact funext fun J => evalVar_single_zero A _
    refine ⟨u₀ + D (x - R u₀), Prod.ext ?_ ?_⟩
    · show R (u₀ + D (x - R u₀)) = x
      rw [map_add, hRD, add_sub_cancel]
    · show P (u₀ + D (x - R u₀)) = Submodule.Quotient.mk v
      rw [map_add, hPD, add_zero, hu₀]
  have key : ∀ (GU : U.biCentralizer) (GW : W.biCentralizer) (GQ : Q.biCentralizer),
      (∀ u, f (GU.1 u) = GW.1 (f u)) → (∀ v, A (GQ.1 v) = GQ.1 (A v)) →
      (∀ u : ℕ →₀ Q.carrier, GW.1 u = (1 : k) • Finsupp.mapRange.linearMap GQ.1 u) →
      (∀ y, R (U.hochschildEnd S GU y) = W.hochschildEnd S GW (R y)) ∧
        ∀ y, P (U.hochschildEnd S GU y) = Q.hochschildEnd T GQ (P y) := by
    intro GU GW GQ hU hGA hW
    have hHf : ∀ y, Hf (U.hochschildEnd S GU y) = W.hochschildEnd S GW (Hf y) :=
      hochschildHom_hochschildEnd S _ GU GW hU
    refine ⟨fun y => ?_, fun y => ?_⟩
    · show divDiffClass Q h.A_mem hr p q (Hf _) = _
      rw [hHf, divDiffClass_hochschildEnd Q h.A_mem hr p q GW GQ 1 hW hGA]
      rfl
    · show evalLastClass Q h.A_mem hr p q (Hf _) = _
      rw [hHf]
      refine Eq.trans ?_ (evalLastClass_hochschildEnd Q h.A_mem hr p q GW GQ 1 (one_mul 1) hW hGA
        (Hf y)).symm
      rw [one_smul]
  have hθ := fun i : Fin n => key ⟨U.theta i.castSucc, U.theta_mem_biCentralizer _⟩
    ⟨W.theta i.castSucc, W.theta_mem_biCentralizer _⟩ ⟨Q.theta i, Q.theta_mem_biCentralizer i⟩
    (fun u => biHom_theta hf.mem_biHom _ u) (fun v => h.comm_A v) (extend_shift_theta Q p q i)
  have hX := fun i : Fin n => key ⟨U.xl i.castSucc, xl_mem_biCentralizer U _⟩
    ⟨W.xl i.castSucc, xl_mem_biCentralizer W _⟩ ⟨Q.xl i, xl_mem_biCentralizer Q i⟩
    (fun u => hf.xl _ u) (fun v => (mem_biHom_of_mem_biCentralizer h.A_mem).1 i v)
    (extend_shift_xl Q p q i)
  have hdHf : ∀ y, Hf (U.hochschildDifferential S y) = -W.hochschildDifferential S (Hf y) :=
    hochschildHom_d_of_anti _ hfd S
  have hdR : ∀ y, R (U.hochschildDifferential S y) + W.hochschildDifferential S (R y) = 0 :=
    fun y => by
      show divDiffClass Q h.A_mem hr p q (Hf _) + _ = 0
      rw [hdHf, map_neg, show W.hochschildDifferential S = W.hochschildEnd S
          ⟨W.d, d_mem_biCentralizer W⟩ from rfl,
        divDiffClass_hochschildEnd Q h.A_mem hr p q _ ⟨Q.d, d_mem_biCentralizer Q⟩ _
          (extend_shift_d Q p q) h.A_d]
      exact neg_add_cancel _
  have hdP : ∀ y, Q.hochschildDifferential T (P y) =
      ((-signUnit k q : kˣ) : k) • P (U.hochschildDifferential S y) := fun y => by
    show _ = _ • evalLastClass Q h.A_mem hr p q (Hf _)
    rw [hdHf, map_neg, Units.val_neg, neg_smul, smul_neg, neg_neg]
    exact evalLastClass_hochschildEnd Q h.A_mem hr p q ⟨W.d, d_mem_biCentralizer W⟩
      ⟨Q.d, d_mem_biCentralizer Q⟩ _ (signUnit_mul_self q) (extend_shift_d Q p q) h.A_d (Hf y)
  have hPmem : ∀ a j b, ∀ y ∈ U.hochschildPiece S a j b,
      P y ∈ Q.hochschildPiece T (a + (c - p + 2)) (j + -1) (b + (e - q)) := by
    intro a j b y hy
    have := evalLastClass_mem Q h.A_mem hr p q h.A_piece
      (hochschildHom_mem_hochschildPiece S hf hy)
    rwa [show a + c - p + 2 = a + (c - p + 2) by ring, sub_eq_add_neg j,
      show b + e - q = b + (e - q) by ring] at this
  have hRmem : ∀ a j b, ∀ y ∈ U.hochschildPiece S a j b,
      R y ∈ W.hochschildPiece S (a + c - 2) j (b + e) := by
    intro a j b y hy
    obtain ⟨z, hz, hzy⟩ := hochschildHom_mem_hochschildPiece S hf hy
    refine ⟨⟨divDiffCochain Q A p q z.1, by
      rw [LinearMap.mem_ker, ← divDiffCochain_koszulOn Q h.A_mem hr, LinearMap.mem_ker.mp z.2,
        map_zero]⟩, (mem_koszulPiece _ _).mpr fun I => ?_,
      congrArg (divDiffClass Q h.A_mem hr p q) hzy⟩
    obtain ⟨h₁, h₂⟩ := (mem_koszulPiece _ _).mp hz I
    refine ⟨?_, fun hne => (congrArg (divDiff A) (h₂ hne)).trans (map_zero _)⟩
    show divDiff A (z.1 I) ∈ Q.extendPiece (a + c - 2 + 2 * j - p) (b + e - q)
    change z.1 I ∈ Q.extendPiece (a + c + 2 * j - p) (b + e - q) at h₁
    rw [show a + c - 2 + 2 * j - p = a + c + 2 * j - p - 2 by ring]
    exact Q.divDiff_mem_extendPiece h.A_piece h₁
  refine nonempty_reducedBlockHomology_twist_equiv_of_retraction φ hr1 (by omega) hr R P
    ⟨hinj, hsurj⟩ ⟨fun i i' hii hi z => ?_, fun i i' hi hi' z => ?_⟩
    ⟨fun i i' hii _ z => ?_, fun i i' hi hi' z => ?_⟩ (-signUnit k q) hdP hdR hRD hPD
    (p := c - 2) (q := e) (fun a j b y hy => by rw [← add_sub_assoc]; exact hRmem a j b y hy)
    hPmem a j b
  · obtain rfl : i' = i := Fin.ext hii.symm
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr
      fun h : i' = Fin.last n => by simp [h] at hi; omega
    exact (hθ l).1 z
  · obtain rfl : i' = i := Fin.ext (hi'.trans hi.symm)
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr
      fun h : i' = Fin.last n => by simp [h] at hi; omega
    exact (hX l).1 z
  · obtain rfl : i = i'.castSucc := Fin.ext hii
    exact (hθ i').2 z
  · obtain rfl : i = i'.castSucc := Fin.ext (hi.trans hi'.symm)
    exact (hX i').2 z

end Equivs

end FurtherTheory
