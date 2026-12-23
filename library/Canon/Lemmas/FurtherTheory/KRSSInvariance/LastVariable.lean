import Canon.KnotsQuivers.ColouredHomology
import Canon.Lemmas.Soergel.EvalVar
import Canon.Lemmas.Soergel.Yified.HochschildHom

/-!
# Cochains outside a block and the last variable

When the last variable lies outside the block, a cochain in the variables outside the block is a
pair of cochains in the old ones: its values on the sets without the last variable and on those
with it. The Koszul differential acts on both, and the operator of the last variable goes from
the first to the second with the sign of the number of old variables.

## Main definitions

* `FurtherTheory.restPart`, `FurtherTheory.lastPart`, `FurtherTheory.joinParts`.
* `FurtherTheory.classMap`: the map of classes of a map of cochains.

## Main results

* `FurtherTheory.restPart_koszulOn`, `FurtherTheory.lastPart_koszulOn`.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex KnotsQuivers

variable {k : Type} [CommRing k]

section ClassMap

variable {n m : ℕ} {M : BimoduleComplex k n} {N : BimoduleComplex k m} {S : Finset (Fin n)}
  {T : Finset (Fin m)}

/-- A map of cochains that commutes with the Koszul differentials, on classes. -/
def classMap (L : M.KoszulCochains S →ₗ[k] N.KoszulCochains T)
    (h : ∀ φ, L (M.koszulOn S φ) = N.koszulOn T (L φ)) :
    M.HochschildTotal S →ₗ[k] N.HochschildTotal T :=
  Submodule.mapQ _ _
    (L.restrict fun φ hφ => by
      rw [LinearMap.mem_ker] at hφ ⊢
      rw [← h, hφ, map_zero])
    (by
      rintro ⟨_, _⟩ ⟨ψ, rfl⟩
      exact ⟨L ψ, (h ψ).symm⟩)

/-- Operators intertwined on cochains are intertwined on classes. -/
theorem classMap_hochschildEnd (L : M.KoszulCochains S →ₗ[k] N.KoszulCochains T)
    (h : ∀ φ, L (M.koszulOn S φ) = N.koszulOn T (L φ)) (A : M.biCentralizer) (B : N.biCentralizer)
    (c : k) (hc : ∀ φ, N.componentwise T B.1 (L φ) = c • L (M.componentwise S A.1 φ))
    (z : M.HochschildTotal S) :
    N.hochschildEnd T B (classMap L h z) = c • classMap L h (M.hochschildEnd S A z) := by
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ z
  exact congrArg Submodule.Quotient.mk (Subtype.ext (hc v.1))

/-- The classes that vanish are those of coboundaries. -/
theorem mk_eq_zero_iff (v : ↥(LinearMap.ker (M.koszulOn S))) :
    (Submodule.Quotient.mk v : M.HochschildTotal S) = 0 ↔ ∃ ψ, M.koszulOn S ψ = v.1 :=
  Submodule.Quotient.mk_eq_zero _

end ClassMap

variable {n : ℕ} (U : BimoduleComplex k (n + 1)) (r : ℕ)

/-- The preimage among the old variables of a set of variables outside the block. -/
def oldPart (I : {I : Finset (Fin (n + 1)) // I ⊆ outsideBlock (n + 1) r}) :
    {J : Finset (Fin n) // J ⊆ outsideBlock n r} :=
  ⟨I.1.preimage Fin.castSucc (Fin.castSucc_injective n).injOn, fun i hi => by
    have h := I.2 (Finset.mem_preimage.mp hi)
    simpa [outsideBlock] using h⟩

/-- A set of old variables outside the block. -/
def restIdx (J : {J : Finset (Fin n) // J ⊆ outsideBlock n r}) :
    {I : Finset (Fin (n + 1)) // I ⊆ outsideBlock (n + 1) r} :=
  ⟨J.1.map Fin.castSuccEmb, fun i hi => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hi
    simpa [outsideBlock] using J.2 hl⟩

variable {r} (hr : r ≤ n)

/-- A set of old variables outside the block, with the last variable. -/
def lastIdx (J : {J : Finset (Fin n) // J ⊆ outsideBlock n r}) :
    {I : Finset (Fin (n + 1)) // I ⊆ outsideBlock (n + 1) r} :=
  ⟨insert (Fin.last n) (restIdx r J).1,
    Finset.insert_subset (by simpa [outsideBlock] using hr) (restIdx r J).2⟩

variable (r) in
/-- The values of a cochain on the sets without the last variable. -/
def restPart : U.KoszulCochains (outsideBlock (n + 1) r) →ₗ[k]
    U.restrict.KoszulCochains (outsideBlock n r) :=
  LinearMap.funLeft k U.carrier (restIdx r)

/-- The values of a cochain on the sets with the last variable. -/
def lastPart : U.KoszulCochains (outsideBlock (n + 1) r) →ₗ[k]
    U.restrict.KoszulCochains (outsideBlock n r) :=
  LinearMap.funLeft k U.carrier (lastIdx hr)

/-- The cochain with given values on the sets without and with the last variable. -/
def joinParts (a b : U.restrict.KoszulCochains (outsideBlock n r)) :
    U.KoszulCochains (outsideBlock (n + 1) r) :=
  fun I => if Fin.last n ∈ I.1 then b (oldPart r I) else a (oldPart r I)

/-- A set of old variables does not contain the last one. -/
theorem last_notMem_restIdx (J : {J : Finset (Fin n) // J ⊆ outsideBlock n r}) :
    Fin.last n ∉ (restIdx r J).1 := by
  simp only [restIdx, Finset.mem_map, not_exists, not_and]
  exact fun i _ => Fin.castSucc_ne_last i

/-- The old variables of a set of old variables are that set. -/
theorem oldPart_restIdx (J : {J : Finset (Fin n) // J ⊆ outsideBlock n r}) :
    oldPart r (restIdx r J) = J :=
  Subtype.ext (Finset.ext fun i => by simp [oldPart, restIdx])

/-- The old variables of a set with the last variable added are that set. -/
theorem oldPart_lastIdx (J : {J : Finset (Fin n) // J ⊆ outsideBlock n r}) :
    oldPart r (lastIdx hr J) = J :=
  Subtype.ext (Finset.ext fun i => by simp [oldPart, lastIdx, restIdx])

/-- The part without the last variable of a joined cochain. -/
theorem restPart_joinParts (a b : U.restrict.KoszulCochains (outsideBlock n r)) :
    restPart U r (joinParts U a b) = a := by
  funext J
  show joinParts U a b (restIdx r J) = a J
  exact (if_neg (last_notMem_restIdx J)).trans (congrArg a (oldPart_restIdx J))

/-- The part with the last variable of a joined cochain. -/
theorem lastPart_joinParts (a b : U.restrict.KoszulCochains (outsideBlock n r)) :
    lastPart U hr (joinParts U a b) = b := by
  funext J
  show joinParts U a b (lastIdx hr J) = b J
  exact (if_pos (Finset.mem_insert_self _ _)).trans (congrArg b (oldPart_lastIdx hr J))

/-- A cochain is the join of its two parts. -/
theorem joinParts_parts (φ : U.KoszulCochains (outsideBlock (n + 1) r)) :
    joinParts U (restPart U r φ) (lastPart U hr φ) = φ := by
  funext I
  have h : ∀ i : Fin (n + 1), i ≠ Fin.last n →
      (i ∈ (restIdx r (oldPart r I)).1 ↔ i ∈ I.1) := fun i hi => by
    obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
    simp [restIdx, oldPart]
  by_cases hI : Fin.last n ∈ I.1
  · refine (if_pos hI).trans ?_
    refine congrArg φ (Subtype.ext (Finset.ext fun i => ?_))
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · simp [lastIdx, hI]
    · simp [lastIdx, hi, h i hi]
  · refine (if_neg hI).trans ?_
    refine congrArg φ (Subtype.ext (Finset.ext fun i => ?_))
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · exact iff_of_false (last_notMem_restIdx _) hI
    · exact h i hi

include hr in
/-- A cochain is determined by its two parts. -/
theorem ext_parts {φ ψ : U.KoszulCochains (outsideBlock (n + 1) r)}
    (h₀ : restPart U r φ = restPart U r ψ) (h₁ : lastPart U hr φ = lastPart U hr ψ) : φ = ψ := by
  rw [← joinParts_parts U hr φ, h₀, h₁, joinParts_parts]

/-- The sign of the number of old variables. -/
def signParts : U.restrict.KoszulCochains (outsideBlock n r) →ₗ[k]
    U.restrict.KoszulCochains (outsideBlock n r) :=
  LinearMap.pi fun J => ((-1 : ℤ) ^ J.1.card) • LinearMap.proj J

/-- The value of `signParts`. -/
theorem signParts_apply (φ : U.restrict.KoszulCochains (outsideBlock n r))
    (J : {J : Finset (Fin n) // J ⊆ outsideBlock n r}) :
    signParts U φ J = ((-1 : ℤ) ^ J.1.card) • φ J :=
  rfl

/-- The sign of the number of old variables squares to one. -/
theorem signParts_signParts (φ : U.restrict.KoszulCochains (outsideBlock n r)) :
    signParts U (signParts U φ) = φ := by
  funext J
  rw [signParts_apply, signParts_apply, smul_smul, ← mul_pow]
  norm_num

/-- The operator of the last variable on cochains in the old variables. -/
def lastTheta : U.restrict.KoszulCochains (outsideBlock n r) →ₗ[k]
    U.restrict.KoszulCochains (outsideBlock n r) :=
  componentwiseHom (outsideBlock n r) U.restrict U.restrict (U.theta (Fin.last n))

/-- The sign commutes with the operator of the last variable. -/
theorem signParts_lastTheta (φ : U.restrict.KoszulCochains (outsideBlock n r)) :
    signParts U (lastTheta U φ) = lastTheta U (signParts U φ) :=
  funext fun _ => (map_zsmul (U.theta (Fin.last n)) _ _).symm

/-- The operator of the last variable commutes with the Koszul differential of the old ones. -/
theorem lastTheta_koszulOn (φ : U.restrict.KoszulCochains (outsideBlock n r)) :
    lastTheta U (U.restrict.koszulOn _ φ) = U.restrict.koszulOn _ (lastTheta U φ) :=
  componentwiseHom_koszulOn _
    ⟨fun i => (mem_biHom_of_mem_biCentralizer (U.theta_mem_biCentralizer _)).1 i.castSucc,
      fun i => (mem_biHom_of_mem_biCentralizer (U.theta_mem_biCentralizer _)).2 i.castSucc⟩ φ

/-- The sign anticommutes with the Koszul differential of the old variables. -/
theorem signParts_koszulOn (φ : U.restrict.KoszulCochains (outsideBlock n r)) :
    signParts U (U.restrict.koszulOn _ φ) = -U.restrict.koszulOn _ (signParts U φ) := by
  funext J
  simp only [signParts_apply, koszulOn, LinearMap.sum_apply, Finset.sum_apply, Finset.smul_sum,
    Pi.neg_apply, ← Finset.sum_neg_distrib, Module.End.mul_apply, componentwise_apply,
    exteriorMul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J.1
  · simp only [if_pos hi, map_zsmul, smul_smul, ← neg_smul]
    congr 1
    rw [← Finset.card_erase_add_one hi, pow_succ]
    ring
  · simp [hi]

/-- Adding the last variable does not change the Koszul signs of the old ones. -/
theorem koszulSign_castSucc_insert_last (J : Finset (Fin n)) (i : Fin n) :
    koszulSign (insert (Fin.last n) (J.map Fin.castSuccEmb)) i.castSucc = koszulSign J i := by
  rw [koszulSign, Finset.filter_insert, if_neg (Fin.castSucc_lt_last i).not_gt,
    Finset.filter_map, Finset.card_map]
  simp [koszulSign, Function.comp_def]

/-- The Koszul signs of old variables among old ones. -/
theorem koszulSign_castSucc (J : Finset (Fin n)) (i : Fin n) :
    koszulSign (J.map Fin.castSuccEmb) i.castSucc = koszulSign J i := by
  rw [koszulSign, Finset.filter_map, Finset.card_map]
  simp [koszulSign, Function.comp_def]

/-- The Koszul sign of the last variable is that of the number of the old ones. -/
theorem koszulSign_last (J : Finset (Fin n)) :
    koszulSign (insert (Fin.last n) (J.map Fin.castSuccEmb)) (Fin.last n) = (-1) ^ J.card := by
  rw [koszulSign, Finset.filter_insert, if_neg (lt_irrefl _), Finset.filter_true_of_mem,
    Finset.card_map]
  intro i hi
  obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp hi
  exact Fin.castSucc_lt_last l

include hr in
/-- The variables outside the block are the old ones and the last. -/
theorem outsideBlock_succ :
    outsideBlock (n + 1) r =
      insert (Fin.last n) ((outsideBlock n r).map Fin.castSuccEmb) := by
  ext i
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp [outsideBlock, hr]
  · simp [outsideBlock]

include hr in
/-- The Koszul differential is the term of the last variable plus those of the old ones. -/
theorem koszulOn_apply_split (φ : U.KoszulCochains (outsideBlock (n + 1) r))
    (I : {I : Finset (Fin (n + 1)) // I ⊆ outsideBlock (n + 1) r}) :
    U.koszulOn (outsideBlock (n + 1) r) φ I =
      U.theta (Fin.last n) (U.exteriorMul _ (Fin.last n) φ I) +
        ∑ i ∈ outsideBlock n r, U.theta i.castSucc (U.exteriorMul _ i.castSucc φ I) := by
  simp only [koszulOn, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    componentwise_apply]
  have hn : Fin.last n ∉ (outsideBlock n r).map Fin.castSuccEmb := by simp
  exact (Finset.sum_congr (outsideBlock_succ hr) fun _ _ => rfl).trans
    ((Finset.sum_insert hn).trans (congrArg _ (Finset.sum_map _ _ _)))

include hr in
/-- The Koszul differential on the part without the last variable. -/
theorem restPart_koszulOn (φ : U.KoszulCochains (outsideBlock (n + 1) r)) :
    restPart U r (U.koszulOn _ φ) = U.restrict.koszulOn _ (restPart U r φ) := by
  funext J
  show U.koszulOn _ φ (restIdx r J) = _
  rw [koszulOn_apply_split U hr, exteriorMul_apply, if_neg (last_notMem_restIdx J), map_zero,
    zero_add]
  simp only [koszulOn, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
    componentwise_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (U.theta i.castSucc) ?_
  rw [exteriorMul_apply, exteriorMul_apply]
  refine if_ctx_congr (by simp [restIdx]) (fun hi => ?_) fun _ => rfl
  refine congrArg₂ (· • ·) (koszulSign_castSucc J.1 i) (congrArg φ (Subtype.ext ?_))
  exact (Finset.map_erase _ _ _).symm

/-- The Koszul differential on the part with the last variable. -/
theorem lastPart_koszulOn (φ : U.KoszulCochains (outsideBlock (n + 1) r)) :
    lastPart U hr (U.koszulOn _ φ) = U.restrict.koszulOn _ (lastPart U hr φ) +
      signParts U (lastTheta U (restPart U r φ)) := by
  funext J
  show U.koszulOn _ φ (lastIdx hr J) = _
  refine (koszulOn_apply_split U hr φ _).trans ((add_comm _ _).trans (congrArg₂ (· + ·) ?_ ?_))
  · simp only [koszulOn, LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply,
      componentwise_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (U.theta i.castSucc) ?_
    rw [exteriorMul_apply, exteriorMul_apply]
    refine if_ctx_congr (by simp [lastIdx, restIdx]) (fun hi => ?_) fun _ => rfl
    refine congrArg₂ (· • ·) (koszulSign_castSucc_insert_last J.1 i)
      (congrArg φ (Subtype.ext ?_))
    show (insert (Fin.last n) (J.1.map Fin.castSuccEmb)).erase i.castSucc =
      insert (Fin.last n) ((J.1.erase i).map Fin.castSuccEmb)
    rw [Finset.erase_insert_of_ne (Fin.castSucc_ne_last i).symm, Finset.map_erase]
    rfl
  · refine (congrArg (U.theta (Fin.last n)) ((U.exteriorMul_apply _ _ _ _).trans
      (if_pos (Finset.mem_insert_self _ _)))).trans ((map_zsmul _ _ _).trans ?_)
    refine congrArg₂ (· • ·) (koszulSign_last J.1) (congrArg (U.theta (Fin.last n))
      (congrArg φ (Subtype.ext ?_)))
    exact Finset.erase_insert (last_notMem_restIdx J)

/-- A cochain is a cocycle when its rest part is one and the last part corrects the operator of
the last variable on the rest part. -/
theorem koszulOn_eq_zero_iff (φ : U.KoszulCochains (outsideBlock (n + 1) r)) :
    U.koszulOn _ φ = 0 ↔ U.restrict.koszulOn _ (restPart U r φ) = 0 ∧
      U.restrict.koszulOn _ (lastPart U hr φ) +
        signParts U (lastTheta U (restPart U r φ)) = 0 := by
  constructor
  · intro h
    rw [← restPart_koszulOn U hr, ← lastPart_koszulOn U hr, h, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h₁⟩
    refine ext_parts U hr ?_ ?_
    · rw [restPart_koszulOn U hr, h₀, map_zero]
    · rw [lastPart_koszulOn U hr, h₁, map_zero]

end FurtherTheory
