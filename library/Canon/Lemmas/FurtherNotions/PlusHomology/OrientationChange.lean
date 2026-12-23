/-
Two systems of orientations of a diagram give conjugate twisted differentials.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Homology
import Canon.Lemmas.HeegaardFloer.MaslovParity
import Canon.Lemmas.FurtherNotions.PlusHomology.TwistedSquare

/-!
# Change of orientations in the twisted complex

Two systems of orientations of a diagram differ over every class of discs by a sign, their ratio.
In the complex with totally twisted coefficients a generator comes with a level and a function on
the surface, to which a disc adds its domain, and this function knows the ratio over a class.  So
signs of the generators with a function turn the signed counts for one system into those for the
other, while without functions this needs equivalent systems.

## Main definitions

* `FurtherNotions.PlusHomology.signCycles`: the cycles of two endomorphisms that differ by signs of the
  basis.
* `FurtherNotions.PlusHomology.levelSigns`: signs that do not depend on the level.

## Main results

* `FurtherNotions.PlusHomology.exists_signs`: the signs of the generators with a function.
* `FurtherNotions.PlusHomology.finsum_diskSign_eq`: the signed counts differ by the ratio.
* `FurtherNotions.PlusHomology.linearCombination_smul`: coefficients that differ by signs of the basis
  give conjugate endomorphisms.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FurtherTheory.OrientationSystems

noncomputable section

namespace FurtherNotions.PlusHomology

section Algebra

open Finsupp

variable {B : Type*} {σ : (B → ℤ)ˣ}

/-- The square of a sign is one. -/
theorem unit_mul_self (σ : (B → ℤ)ˣ) (t : B) : (σ : B → ℤ) t * (σ : B → ℤ) t = 1 :=
  congrArg Units.val (Int.units_mul_self (MulEquiv.piUnits σ t))

/-- Signs of the basis change a combination back when they are applied twice. -/
theorem unit_smul_smul (σ : (B → ℤ)ˣ) (v : B →₀ ℤ) : σ • σ • v = v := by
  have h : σ * σ = 1 := Units.ext (funext (unit_mul_self σ))
  rw [smul_smul, h, one_smul]

/-- Signs of the basis change a multiple of a basis element by the sign of this element. -/
theorem unit_smul_single (σ : (B → ℤ)ˣ) (t : B) (r : ℤ) :
    σ • single t r = single t ((σ : B → ℤ) t * r) := by
  classical
  ext u
  rw [Units.smul_def, coe_pointwise_smul, Pi.smul_apply', single_apply, single_apply]
  split_ifs with h
  · rw [h, smul_eq_mul]
  · rw [smul_zero]

/-- Signs of the basis keep the supports. -/
theorem unit_smul_mem_supported {V : Set B} {v : B →₀ ℤ} (hv : v ∈ supported ℤ ℤ V) :
    σ • v ∈ supported ℤ ℤ V := fun b hb => hv (by
  rw [Finset.mem_coe, mem_support_iff] at hb ⊢
  exact fun h => hb (by rw [Units.smul_def, coe_pointwise_smul, Pi.smul_apply', h, smul_zero]))

/-- A map of the basis that changes all signs by one factor commutes with them up to this factor. -/
theorem unit_smul_mapDomain {V : Set B} {f : B → B} {s : ℤ}
    (hf : ∀ b ∈ V, (σ : B → ℤ) (f b) = s * (σ : B → ℤ) b) {v : B →₀ ℤ}
    (hv : v ∈ supported ℤ ℤ V) : σ • mapDomain f v = s • mapDomain f (σ • v) := by
  rw [supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | zero => simp
  | add v w _ _ hv hw => rw [mapDomain_add, smul_add, hv, hw, smul_add, mapDomain_add, smul_add]
  | smul r v _ hv => rw [mapDomain_smul, smul_comm, hv, smul_comm σ, mapDomain_smul, smul_comm]
  | mem v hv =>
    obtain ⟨b, hb, rfl⟩ := hv
    rw [mapDomain_single, unit_smul_single, unit_smul_single, mapDomain_single, hf b hb,
      smul_single, smul_eq_mul, mul_assoc]

/-- **Coefficients that differ by signs of the basis give conjugate endomorphisms.** -/
theorem linearCombination_smul {c c' : B → B → ℤ}
    (h : ∀ t u, c' t u = (σ : B → ℤ) t * (σ : B → ℤ) u * c t u) (v : B →₀ ℤ) :
    linearCombination ℤ (fun t => ∑ᶠ u, single u (c' t u)) (σ • v) =
      σ • linearCombination ℤ (fun t => ∑ᶠ u, single u (c t u)) v := by
  have key : ∀ t, (σ : B → ℤ) t • ∑ᶠ u, single u (c' t u) = σ • ∑ᶠ u, single u (c t u) := by
    intro t
    rw [smul_finsum, ← DistribMulAction.toAddEquiv_apply, AddEquiv.map_finsum]
    refine finsum_congr fun u => ?_
    rw [DistribMulAction.toAddEquiv_apply, unit_smul_single, smul_single, h, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, unit_mul_self, one_mul]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [smul_add, map_add, hv, hw, map_add, smul_add]
  | single t r =>
    rw [unit_smul_single, linearCombination_single, linearCombination_single, mul_comm, mul_smul,
      key, smul_comm]

/-- A bijection of the basis that keeps the coefficients commutes with the endomorphism. -/
theorem linearCombination_mapDomain {c : B → B → ℤ} (f : B ≃ B)
    (h : ∀ t u, c (f t) (f u) = c t u) (v : B →₀ ℤ) :
    linearCombination ℤ (fun t => ∑ᶠ u, single u (c t u)) (mapDomain f v) =
      mapDomain f (linearCombination ℤ (fun t => ∑ᶠ u, single u (c t u)) v) := by
  have key : ∀ t, ∑ᶠ u, single u (c (f t) u) = mapDomain f (∑ᶠ u, single u (c t u)) := by
    intro t
    rw [← equivMapDomain_eq_mapDomain, ← domCongr_apply, AddEquiv.map_finsum,
      ← finsum_comp_equiv f]
    refine finsum_congr fun u => ?_
    rw [domCongr_apply, equivMapDomain_single, h]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [mapDomain_add, map_add, hv, hw, map_add, mapDomain_add]
  | single t r =>
    rw [mapDomain_single, linearCombination_single, linearCombination_single, mapDomain_smul, key]

/-- **Two maps of one group onto the Laurent polynomials see the same sign**: if the kernel of the
first lies in that of the second, `U` acts through both as itself, and another map acts through the
first as `U ^ k` and through the second as `ε U ^ k`, then `ε = 1`. -/
theorem eq_one_of_quotients {C : Type*} [AddCommGroup C] {e₁ e₂ : C →ₗ[ℤ] (ℤ →₀ ℤ)}
    (hker : ∀ v, e₁ v = 0 → e₂ v = 0) (hs : Function.Surjective e₂) {U F : C → C} {k ε : ℤ}
    (h₁ : ∀ v, e₁ (U v) = mapDomain (fun m => m + 1) (e₁ v))
    (h₂ : ∀ v, e₂ (U v) = mapDomain (fun m => m + 1) (e₂ v))
    (h₁' : ∀ v, e₁ (F v) = mapDomain (fun m => m + k) (e₁ v))
    (h₂' : ∀ v, e₂ (F v) = ε • mapDomain (fun m => m + k) (e₂ v)) : ε = 1 := by
  have iter : ∀ (e : C →ₗ[ℤ] (ℤ →₀ ℤ)), (∀ v, e (U v) = mapDomain (fun m => m + 1) (e v)) →
      ∀ (n : ℕ) v, e (U^[n] v) = mapDomain (fun m : ℤ => m + n) (e v) := by
    intro e he n v
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact mapDomain_id.symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', he, ih, ← mapDomain_comp]
      refine congrArg (mapDomain · _) (funext fun m => ?_)
      simp only [Function.comp_apply, Nat.cast_succ, add_assoc]
  obtain ⟨v, hv⟩ := hs (single 0 1)
  obtain ⟨m, n, hmn⟩ : ∃ m n : ℕ, k + m = n := ⟨(-k).toNat, k.toNat, by omega⟩
  have h : e₁ (U^[m] (F v) - U^[n] v) = 0 := by
    rw [map_sub, iter e₁ h₁, iter e₁ h₁, h₁', ← mapDomain_comp, sub_eq_zero]
    refine congrArg (mapDomain · _) (funext fun i => ?_)
    simp only [Function.comp_apply, add_assoc, hmn]
  have h' := hker _ h
  rw [map_sub, iter e₂ h₂, iter e₂ h₂, h₂', hv, mapDomain_single, smul_single, mapDomain_single,
    mapDomain_single, zero_add, zero_add, hmn, ← single_sub, single_eq_zero, sub_eq_zero] at h'
  simpa using h'

variable {δ δ' : Module.End ℤ (B →₀ ℤ)} {V : Set B}

/-- Signs that conjugate one endomorphism into another conjugate this one back. -/
theorem conj_symm (hδ : ∀ v, δ' (σ • v) = σ • δ v) (v : B →₀ ℤ) : δ (σ • v) = σ • δ' v := by
  rw [← unit_smul_smul σ (δ (σ • v)), ← hδ, unit_smul_smul]

/-- Signs that conjugate one endomorphism into another turn boundaries into boundaries. -/
theorem unit_smul_mem_map (hδ : ∀ v, δ' (σ • v) = σ • δ v) {v : B →₀ ℤ}
    (hv : v ∈ (supported ℤ ℤ V).map δ) : σ • v ∈ (supported ℤ ℤ V).map δ' := by
  obtain ⟨u, hu, rfl⟩ := hv
  exact ⟨σ • u, unit_smul_mem_supported hu, hδ u⟩

/-- Signs that conjugate one endomorphism into another turn cycles into cycles. -/
def signCycles (V : Set B) (hδ : ∀ v, δ' (σ • v) = σ • δ v) :
    ↥(LinearMap.ker δ ⊓ supported ℤ ℤ V) →ₗ[ℤ] ↥(LinearMap.ker δ' ⊓ supported ℤ ℤ V) where
  toFun v := ⟨σ • (v : B →₀ ℤ), (hδ v).trans (by rw [v.2.1, smul_zero]),
    unit_smul_mem_supported v.2.2⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (smul_comm _ _ _)

end Algebra

section Discs

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} (hg : 0 < D.genus)
  {x y : D.Generator}
include hg

omit hg in
/-- The index of a class from a generator to itself is even. -/
theorem exists_isMaslovIndex_two_mul (ψ : DiskClass D x x) :
    ∃ k, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ (2 * k) := by
  have : Nonempty D.Surface := ⟨D.basepoint⟩
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab ψ
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := id x.2
  choose τ hτ using hp
  choose υ hυ using hq
  obtain rfl : (fun j => D.lower j (τ j)) = p := funext hτ
  obtain rfl : (fun j => D.upper j (υ j)) = q := funext hυ
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hpx.trans hqx.symm)
  have h := MaslovParity.negOnePow_eq_of_isMaslovIndex ha hb hab hμ hpx hρ hpx hρ
  rw [Int.units_mul_self, Int.negOnePow_eq_one_iff] at h
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 h
  exact ⟨k, hμ⟩

/-- **The ratio is read off the function that a class adds.** -/
theorem ratio_eq_of_shift {or or₂ : D.Orientations} {φ ψ : DiskClass D x y}
    (h : (shift D.basepoint φ).2 = (shift D.basepoint ψ).2) : ratio or or₂ φ = ratio or or₂ ψ := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨g, hψ⟩ := exists_isDomain ψ
  obtain ⟨η, hη, hr⟩ := exists_inverse hg ψ
  have hc : ∀ p ∈ offDiagram D, f p + -g p = f D.basepoint - g D.basepoint := fun p hp => by
    have h₁ := ((eq_shift_iff basepoint_mem hf).1 rfl).2.1 p hp
    rw [h, ((eq_shift_iff basepoint_mem hψ).1 rfl).2.1 p hp] at h₁
    linarith
  have e := ratio_eq_one hg (or := or) (or₂ := or₂)
    (isDomain_juxtapose x.2 y.2 x.2 hf (hη g hψ)) hc
  rw [ratio_juxtapose hg, hr] at e
  exact mul_right_cancel (e.trans (Int.units_mul_self _).symm)

/-- **The signs of the generators with a function**: two systems of orientations differ over every
class by the signs at its ends, where the function grows by that of the class. -/
theorem exists_signs (or or₂ : D.Orientations) (x₀ : D.Generator) :
    ∃ σ : D.Generator × (D.Surface → ℤ) → ℤˣ, σ (x₀, 0) = 1 ∧
      ∀ a b (φ : DiskClass D a.1 b.1), a.2 + (shift D.basepoint φ).2 = b.2 →
        σ b = σ a * ratio or or₂ φ := by
  let r (a b : D.Generator × (D.Surface → ℤ)) : Prop :=
    ∃ φ : DiskClass D a.1 b.1, a.2 + (shift D.basepoint φ).2 = b.2
  have symm : ∀ {a b}, r a b → r b a := by
    rintro a b ⟨φ, hφ⟩
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨η, hη, -⟩ := exists_inverse hg φ
    have h : shift D.basepoint φ + shift D.basepoint η = 0 := by
      rw [shift_juxtapose basepoint_mem]
      refine ((eq_shift_iff basepoint_mem (isDomain_juxtapose a.1.2 b.1.2 a.1.2 hf (hη f hf))).2
        ?_).symm
      simp
    exact ⟨η, by rw [← hφ, add_assoc, ← Prod.snd_add, h, Prod.snd_zero, add_zero]⟩
  have trans : ∀ {a b c}, r a b → r b c → r a c := by
    rintro a b c ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    exact ⟨juxtapose φ ψ, by
      rw [← shift_juxtapose basepoint_mem, Prod.snd_add, ← add_assoc, hφ, hψ]⟩
  have refl : ∀ a, r a a := fun a =>
    let φ : DiskClass D a.1 a.1 := (classEquiv a.1.2 a.1.2).symm (Path.Homotopic.Quotient.refl _)
    have h : r a (a.1, a.2 + (shift D.basepoint φ).2) := ⟨φ, rfl⟩
    trans h (symm h)
  let s : Setoid (D.Generator × (D.Surface → ℤ)) := ⟨r, refl, symm, trans⟩
  have hout : ∀ a, r (⟦a⟧ : Quotient s).out a := fun a => Quotient.mk_out a
  choose φ hφ using hout
  have key : ∀ a b (ψ : DiskClass D a.1 b.1), a = (⟦b⟧ : Quotient s).out →
      a.2 + (shift D.basepoint ψ).2 = b.2 → ratio or or₂ (φ b) = ratio or or₂ ψ := by
    rintro _ b ψ rfl hψ
    exact ratio_eq_of_shift hg (add_left_cancel ((hφ b).trans hψ.symm))
  refine ⟨fun a => ratio or or₂ (φ (x₀, 0)) * ratio or or₂ (φ a), Int.units_mul_self _,
    fun a b ψ h => ?_⟩
  rw [mul_assoc, ← ratio_juxtapose hg]
  refine congrArg _ (key _ b (juxtapose (φ a) ψ) (congrArg Quotient.out (Quotient.sound ⟨ψ, h⟩)) ?_)
  rw [← shift_juxtapose basepoint_mem, Prod.snd_add, ← add_assoc, hφ, h]

omit hg in
variable (D) in
/-- Signs of the generators with a function as signs of those with a level and a function. -/
def levelSigns (σ : D.Generator × (D.Surface → ℤ) → ℤˣ) :
    (D.Generator × ℤ × (D.Surface → ℤ) → ℤ)ˣ :=
  MulEquiv.piUnits.symm fun t => σ (t.1, t.2.2)

/-- Signed counts over classes with one ratio differ by it. -/
theorem finsum_diskSign_eq {or or₂ : D.Orientations} {ε : ℤˣ} {C : DiskClass D x y → Prop}
    [DecidablePred C] (h : ∀ φ, C φ → ratio or or₂ φ = ε) (J : D.StructurePath) :
    (∑ᶠ φ : DiskClass D x y, if C φ then
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : D.SymProduct) y φ, CoherentOrientation.diskSign or₂ J φ O
      else 0) = ε * ∑ᶠ φ : DiskClass D x y, if C φ then
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : D.SymProduct) y φ, CoherentOrientation.diskSign or J φ O
      else 0 := by
  rw [mul_finsum]
  refine finsum_congr fun φ => ?_
  split_ifs with hφ
  · rw [mul_finsum_mem, ← h φ hφ]
    exact finsum_congr fun O => finsum_congr fun _ => diskSign_eq hg J φ O
  · rw [mul_zero]

end Discs

end FurtherNotions.PlusHomology

end
