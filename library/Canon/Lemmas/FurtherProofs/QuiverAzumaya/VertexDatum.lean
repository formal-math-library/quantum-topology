/-
The root datum of a product of general linear groups.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionVector
import Canon.Lemmas.RootDatum.HighestWeight.Representation

/-!
# The root datum of `∏ GL_(d v)`

The product of the groups `GL_(d v)` as a reductive datum, whose weights are the families of
integers on the coordinates of all vertices, and its representations from operators for the simple
roots of the vertices.

## Main definitions

* `FurtherProofs.QuiverAzumaya.vertexDatum`: the datum.
* `FurtherProofs.QuiverAzumaya.weightRep`: the representation of given operators.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius

variable {V : Type*} (d : V → ℕ)

/-- The coordinate `p` at the vertex of a simple root. -/
def lowSlot (p : Σ v, Fin (d v - 1)) : Σ v, Fin (d v) := ⟨p.1, lowIdx p.2⟩

/-- The coordinate `p + 1` at the vertex of a simple root. -/
def highSlot (p : Σ v, Fin (d v - 1)) : Σ v, Fin (d v) := ⟨p.1, highIdx p.2⟩

variable {d}

theorem lowSlot_injective : Function.Injective (lowSlot d) := by
  rintro ⟨v, p⟩ ⟨w, r⟩ h
  obtain rfl : v = w := congrArg Sigma.fst h
  have := eq_of_heq (Sigma.mk.inj h).2
  simpa [lowIdx, Fin.ext_iff] using this

theorem highSlot_injective : Function.Injective (highSlot d) := by
  rintro ⟨v, p⟩ ⟨w, r⟩ h
  obtain rfl : v = w := congrArg Sigma.fst h
  have := eq_of_heq (Sigma.mk.inj h).2
  simpa [highIdx, Fin.ext_iff] using this

theorem lowSlot_ne_highSlot (p : Σ v, Fin (d v - 1)) : lowSlot d p ≠ highSlot d p := fun h => by
  have := eq_of_heq (Sigma.mk.inj h).2
  simp [lowIdx, highIdx, Fin.ext_iff] at this

variable [DecidableEq V]

variable (d) in
/-- The simple root `ε_p - ε_(p + 1)` at a vertex. -/
def vertexRoot (p : Σ v, Fin (d v - 1)) : (Σ v, Fin (d v)) → ℤ :=
  Pi.single (lowSlot d p) 1 - Pi.single (highSlot d p) 1

omit [DecidableEq V] in
variable (d) in
/-- The simple coroot `x ↦ x_p - x_(p + 1)` at a vertex. -/
def vertexCoroot (p : Σ v, Fin (d v - 1)) : ((Σ v, Fin (d v)) → ℤ) →+ ℤ :=
  Pi.evalAddMonoidHom (fun _ => ℤ) (lowSlot d p) - Pi.evalAddMonoidHom (fun _ => ℤ) (highSlot d p)

omit [DecidableEq V] in
theorem vertexCoroot_apply (p : Σ v, Fin (d v - 1)) (x : (Σ v, Fin (d v)) → ℤ) :
    vertexCoroot d p x = x (lowSlot d p) - x (highSlot d p) :=
  rfl

/-- The pairing of a simple root with a simple coroot. -/
theorem vertexCoroot_vertexRoot (p r : Σ v, Fin (d v - 1)) :
    vertexCoroot d p (vertexRoot d r) =
      (if p = r then 2 else 0) - (if highSlot d p = lowSlot d r then 1 else 0) -
        if highSlot d r = lowSlot d p then 1 else 0 := by
  simp only [vertexCoroot_apply, vertexRoot, Pi.sub_apply, Pi.single_apply,
    lowSlot_injective.eq_iff, highSlot_injective.eq_iff]
  have : (lowSlot d p = highSlot d r) = (highSlot d r = lowSlot d p) := propext eq_comm
  simp only [this]
  split_ifs <;> norm_num

variable (d) in
/-- The Cartan datum of a product of general linear groups. -/
def vertexCartan : CartanDatum (Σ v, Fin (d v - 1)) :=
  CartanDatum.ofSymm (Matrix.of fun p r => vertexCoroot d p (vertexRoot d r))
    (fun p => by
      have h : highSlot d p ≠ lowSlot d p := (lowSlot_ne_highSlot p).symm
      simp [vertexCoroot_vertexRoot, h])
    (fun p r h => by
      simp only [Matrix.of_apply, vertexCoroot_vertexRoot, if_neg h]
      split_ifs <;> norm_num)
    (Matrix.IsSymm.ext fun p r => by
      simp only [Matrix.of_apply, vertexCoroot_vertexRoot, @eq_comm _ p r]
      ring)

variable [Fintype V]

/-- The length of a combination of the simple roots is that of its coordinates. -/
theorem rootNorm_vertexCartan (β : (Σ v, Fin (d v - 1)) → ℤ) :
    (vertexCartan d).rootNorm β = ∑ s, (∑ p, β p * vertexRoot d p s) ^ 2 := by
  have hco : ∀ p (x : (Σ v, Fin (d v)) → ℤ), vertexCoroot d p x = ∑ s, vertexRoot d p s * x s :=
    fun p x => by
      simp [vertexCoroot_apply, vertexRoot, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
  have hc : ∀ p r, (vertexCartan d).cartan p r = ∑ s, vertexRoot d p s * vertexRoot d r s :=
    fun p r => hco p _
  have hd : ∀ p, ((vertexCartan d).d p : ℤ) = 1 := fun _ => rfl
  have e : ∀ p r, β p * (β r * (vertexCartan d).cartan p r) =
      ∑ s, β p * vertexRoot d p s * (β r * vertexRoot d r s) := fun p r => by
    rw [hc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hd, one_mul, Finset.mul_sum]
  simp only [pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Σ v, Fin (d v))))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Σ v, Fin (d v))))]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact e p r

/-- The simple roots are independent. -/
theorem eq_zero_of_sum_vertexRoot {β : (Σ v, Fin (d v - 1)) → ℤ}
    (h : ∀ s, ∑ p, β p * vertexRoot d p s = 0) : β = 0 := by
  suffices key : ∀ (n : ℕ) (p : Σ v, Fin (d v - 1)), (p.2 : ℕ) = n → β p = 0 from
    funext fun p => key _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    have h' := h (lowSlot d p)
    simp only [vertexRoot, Pi.sub_apply, Pi.single_apply, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, lowSlot_injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at h'
    rw [Finset.sum_eq_zero fun r _ => ?_, sub_zero] at h'
    · exact h'
    · split_ifs with hr
      · obtain ⟨v, p⟩ := p
        obtain ⟨w, r⟩ := r
        obtain rfl : v = w := congrArg Sigma.fst hr
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj hr).2)
        simp only [lowIdx, highIdx] at this hp
        exact ih r (by omega) _ rfl
      · rfl

theorem isFiniteType_vertexCartan : (vertexCartan d).IsFiniteType := fun β hβ => by
  rw [rootNorm_vertexCartan]
  refine (Finset.sum_nonneg fun s _ => sq_nonneg _).lt_of_ne fun h => hβ ?_
  exact eq_zero_of_sum_vertexRoot fun s => pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _).1 h.symm s (Finset.mem_univ s))

variable (d) in
/-- The root datum of a product of general linear groups. -/
def vertexDatum : ReductiveDatum (Σ v, Fin (d v - 1)) ((Σ v, Fin (d v)) → ℤ) where
  cartan := vertexCartan d
  isFiniteType := isFiniteType_vertexCartan
  isNormalized := fun _ hs _ => ⟨hs.choose, hs.choose_spec, rfl⟩
  root := vertexRoot d
  coroot := vertexCoroot d
  coroot_root _ _ := rfl

section Representation

open FurtherNotions.QuantumGroup.ReductiveDatum FurtherNotions.QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) {k : Type*} [Field k] {M : Type*} [AddCommGroup M]
  [Module k M]

/-- The indices of the simple roots of a reductive datum. -/
def simpleEquiv : I ≃ (base G).support :=
  IsFiniteType.supportEquiv (Module.Dual.eval ℤ Λ) G.coroot_root G.isFiniteType

theorem root_simpleEquiv (i : I) : (rootDatum G).root (simpleEquiv G i) = G.root i :=
  rootDatum_root_simpleIndex G i

theorem coroot'_simpleEquiv (i : I) (μ : Λ) :
    (rootDatum G).coroot' (simpleEquiv G i) μ = G.coroot i μ := by
  change (rootDatum G).toLinearMap μ ((rootDatum G).coroot (simpleIndex G.cartan i)) = _
  rw [rootDatum_coroot_simpleIndex]
  rfl

/-- The representation of a reductive datum with given weight spaces and given operators for the
simple roots. -/
def weightRep (wt : Λ → Submodule k M) (e f : I → Module.End k M) (hind : iSupIndep wt)
    (htop : ⨆ μ, wt μ = ⊤) (he : ∀ i μ, ∀ x ∈ wt μ, e i x ∈ wt (μ + G.root i))
    (hf : ∀ i μ, ∀ x ∈ wt μ, f i x ∈ wt (μ - G.root i))
    (hc : ∀ i j μ, ∀ x ∈ wt μ,
      e i (f j x) - f j (e i x) = if i = j then ((G.coroot i μ : ℤ) : k) • x else 0) :
    RootPairing.Base.WeightRep k (base G) M where
  wt := wt
  e i := e ((simpleEquiv G).symm i)
  f i := f ((simpleEquiv G).symm i)
  iSupIndep_wt := hind
  iSup_wt := htop
  e_mem i μ x hx := by
    have h := he ((simpleEquiv G).symm i) μ x hx
    rwa [← root_simpleEquiv, Equiv.apply_symm_apply] at h
  f_mem i μ x hx := by
    have h := hf ((simpleEquiv G).symm i) μ x hx
    rwa [← root_simpleEquiv, Equiv.apply_symm_apply] at h
  comm i j μ x hx := by
    rw [hc _ _ μ x hx, ← coroot'_simpleEquiv, Equiv.apply_symm_apply]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]

end Representation

end FurtherProofs.QuiverAzumaya

end
