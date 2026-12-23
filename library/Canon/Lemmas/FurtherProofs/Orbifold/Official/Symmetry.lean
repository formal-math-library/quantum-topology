/-
Groups of automorphisms of a marked bundle which act freely on the critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BundleIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CarriedPath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GaugeIso

/-!
# Automorphisms of marked bundles

The isomorphisms of marked connections may be more than the gauge transformations of determinant
one.  If they act freely on the critical connections, they are a group of exponent two which acts
freely on the classes of critical connections over the orbifold.

## Main definition

* `IsSymmetryGroup g π L 𝔗`: groups of automorphisms which keep the data.

## Main result

* `IsSymmetryGroup.exists_subgroup`: the group which acts on the classes.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- A group of relations whose squares are trivial, and which are trivial or free, acts on the
classes. -/
private theorem exists_subgroup_of_rel {α ι : Type*} {s : Setoid α} {T : Set ι}
    {r : ι → α → α → Prop} (h : ∀ τ ∈ T, ∀ a, ∃ b, r τ a b)
    (hm : ∀ τ ∈ T, ∀ σ ∈ T, ∃ ρ ∈ T, ∀ {a b c}, r τ a b → r σ b c → r ρ a c)
    (he : ∀ τ ∈ T, ∀ {a a' b b'}, r τ a b → r τ a' b' → a ≈ a' → b ≈ b')
    (h2 : ∀ τ ∈ T, ∀ {a b c}, r τ a b → r τ b c → a ≈ c) (h1 : ∃ τ ∈ T, ∀ a b, r τ a b → a ≈ b)
    (hg : ∀ {a b : α}, a ≈ b → ∃ τ ∈ T, r τ a b)
    (hf : ∀ τ ∈ T, ∀ {a b}, r τ a b → a ≈ b → ∀ c d, r τ c d → c ≈ d) :
    ∃ Γ : Subgroup (Equiv.Perm (Quotient s)), (∀ γ ∈ Γ, γ * γ = 1) ∧
      (∀ γ ∈ Γ, ∀ s, γ s = s → γ = 1) ∧ (∀ γ ∈ Γ, ∃ τ ∈ T, ∀ a b, r τ a b → γ ⟦a⟧ = ⟦b⟧) ∧
        ∀ a b : α, (∃ γ ∈ Γ, γ ⟦a⟧ = ⟦b⟧) ↔ ∃ τ ∈ T, r τ a b := by
  let G (γ : Equiv.Perm (Quotient s)) (τ : ι) : Prop := ∀ a b, r τ a b → γ ⟦a⟧ = ⟦b⟧
  have hG {γ : Equiv.Perm (Quotient s)} (hγ : ∃ τ ∈ T, G γ τ) : γ * γ = 1 := by
    obtain ⟨τ, hτ, hγ⟩ := hγ
    refine Equiv.ext fun x => Quotient.inductionOn x fun a => ?_
    obtain ⟨b, hb⟩ := h τ hτ a
    obtain ⟨c, hc⟩ := h τ hτ b
    rw [Equiv.Perm.mul_apply, hγ a b hb, hγ b c hc]
    exact Quotient.sound (Setoid.symm (h2 τ hτ hb hc))
  refine ⟨{ carrier := {γ | ∃ τ ∈ T, G γ τ}, mul_mem' := ?_, one_mem' := ?_, inv_mem' := ?_ },
    fun γ hγ => hG hγ, ?_, fun γ hγ => hγ, fun a b => ⟨?_, ?_⟩⟩
  · rintro γ γ' ⟨τ, hτ, hγ⟩ ⟨σ, hσ, hγ'⟩
    obtain ⟨ρ, hρ, h3⟩ := hm σ hσ τ hτ
    refine ⟨ρ, hρ, fun a d hd => ?_⟩
    obtain ⟨b, hb⟩ := h σ hσ a
    obtain ⟨c, hc⟩ := h τ hτ b
    rw [Equiv.Perm.mul_apply, hγ' a b hb, hγ b c hc]
    exact Quotient.sound (he ρ hρ (h3 hb hc) hd (Setoid.refl a))
  · obtain ⟨τ, hτ, h3⟩ := h1
    exact ⟨τ, hτ, fun a b hb => Quotient.sound (h3 a b hb)⟩
  · intro γ hγ
    rwa [inv_eq_of_mul_eq_one_right (hG hγ)]
  · rintro γ ⟨τ, hτ, hγ⟩ x hx
    induction x using Quotient.inductionOn with | h a
    obtain ⟨b, hb⟩ := h τ hτ a
    refine Equiv.ext fun y => Quotient.inductionOn y fun c => ?_
    obtain ⟨d, hd⟩ := h τ hτ c
    have hab : a ≈ b := Quotient.exact (hx.symm.trans (hγ a b hb))
    rw [hγ c d hd]
    exact Quotient.sound (Setoid.symm (hf τ hτ hb hab c d hd))
  · rintro ⟨γ, ⟨τ, hτ, hγ⟩, hx⟩
    obtain ⟨c, hc⟩ := h τ hτ a
    obtain ⟨σ, hσ, h3⟩ := hg (Quotient.exact ((hγ a c hc).symm.trans hx))
    obtain ⟨ρ, hρ, h4⟩ := hm τ hτ σ hσ
    exact ⟨ρ, hρ, h4 hc h3⟩
  · rintro ⟨τ, hτ, hab⟩
    choose f hf using h τ hτ
    let F : Quotient s → Quotient s := Quotient.map f fun a a' h3 => he τ hτ (hf a) (hf a') h3
    have hF : Function.Involutive F := fun x => Quotient.inductionOn x fun a =>
      Quotient.sound (Setoid.symm (h2 τ hτ (hf a) (hf (f a))))
    have h3 : G hF.toPerm τ := fun a b hb => Quotient.sound (he τ hτ (hf a) hb (Setoid.refl a))
    exact ⟨hF.toPerm, ⟨τ, hτ, h3⟩, h3 a b hab⟩

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The automorphisms `𝔗` of the marked bundle are a group which contains the gauge transformations
of determinant one.  These lift to unit quaternions over the whole orbifold, so that they are
compatible with every lift over every set.  Automorphisms which lift on the set `U` of the marking
alone may be left out.  The group keeps the perturbation and acts freely on the critical
connections. -/
structure IsSymmetryGroup (g : BifoldMetric A) (π : InstantonWeb.Perturbation A U w)
    {P : BifoldBundle A} (L : SpinLift P (U \ (S ∪ w))) (𝔗 : Set (FrameZeroForm A)) : Prop where
  isBundleIso {τ} : τ ∈ 𝔗 → P.IsBundleIso P τ
  mul_mem {τ τ'} : τ ∈ 𝔗 → τ' ∈ 𝔗 → (fun i x => τ i x * τ' i x) ∈ 𝔗
  star_mem {τ} : τ ∈ 𝔗 → (fun i x => star (τ i x)) ∈ 𝔗
  mem_of_isCompatible {τ} : P.IsBundleIso P τ →
    (∀ (R T : Set M) (L' : SpinLift P R), L'.IsCompatible L' T τ) → τ ∈ 𝔗
  keeps {τ} : τ ∈ 𝔗 → Keeps π L L τ
  eq_one {τ B} : τ ∈ 𝔗 → B ∈ criticalForms g π L → Carries τ B B → ∀ i, ∀ x ∈ A.domain i, τ i x = 1

/-- Automorphisms which agree on the charts carry the same connections. -/
private theorem carries_congr {τ σ : FrameZeroForm A} {C D : FrameOneForm A}
    (h : ∀ i, ∀ x ∈ A.domain i, τ i x = σ i x) (hC : Carries τ C D) : Carries σ C D := by
  intro i x hx μ
  have h1 : τ i =ᶠ[nhds x] σ i := Filter.eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) (h i)
  have h2 : pderiv μ (τ i) x = pderiv μ (σ i) x := by rw [pderiv, h1.fderiv_eq, pderiv]
  rw [← h i x hx, ← h2]
  exact hC i x hx μ

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {P : BifoldBundle A}
  {B : FrameOneForm A} {hB : P.IsConnection B} {π : InstantonWeb.Perturbation A U w}
  {L : SpinLift P (U \ (S ∪ w))} {𝔗 : Set (FrameZeroForm A)}
  {R : SliceTerm (quaternionBundle g ho hA hB)}

omit [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] in
/-- Automorphisms of a bundle keep the gauge equivalence of connections. -/
private theorem isGaugeEquivalent_of_carries_of_carries {τ : FrameZeroForm A}
    (hτ : P.IsBundleIso P τ) (hτ' : P.IsBundleIso P fun i x => star (τ i x))
    {C C' D D' : FrameOneForm A} (hC : P.IsConnection C) (hC' : P.IsConnection C')
    (hD : P.IsConnection D) (hD' : P.IsConnection D') (h : Carries τ C D) (h' : Carries τ C' D')
    (hg : (quaternionBundle g ho hA hB).IsGaugeEquivalent (toForm g hA (C - B))
      (toForm g hA (C' - B))) : (quaternionBundle g ho hA hB).IsGaugeEquivalent
        (toForm g hA (D - B)) (toForm g hA (D' - B)) := by
  have h1 := isConnection_carriedForm hτ hB
  have h2 := BifoldConnection.carries_symm hτ.1 hτ.2.1 (carries_carriedForm hτ (B := B))
  have h3 := (isBundleMap_turn g ho hA hB hB hτ' h1 h2).isGaugeEquivalent rfl hg
  rw [(toForm_sub_eq g hA hτ' h1 hB hC h2 hD).1 (BifoldConnection.carries_symm hτ.1 hτ.2.1 h),
    (toForm_sub_eq g hA hτ' h1 hB hC' h2 hD').1 (BifoldConnection.carries_symm hτ.1 hτ.2.1 h')]
  exact h3

/-- **The group of a marked bundle** acts freely on the classes of critical connections. -/
theorem IsSymmetryGroup.exists_subgroup (h : IsSymmetryGroup g π L 𝔗)
    (hR : IsTermOf g ho hA π L hB R) :
    ∃ Γ : Subgroup (Equiv.Perm R.CriticalClass), (∀ γ ∈ Γ, γ * γ = 1) ∧
      (∀ γ ∈ Γ, ∀ s, γ s = s → γ = 1) ∧
      (∀ γ ∈ Γ, ∃ τ ∈ 𝔗, ∀ X Y : {a // R.IsCritical a},
        Carries τ (B + ofForm g hA P X.1) (B + ofForm g hA P Y.1) → γ ⟦X⟧ = ⟦Y⟧) ∧
      ∀ X Y : {a // R.IsCritical a}, (∃ γ ∈ Γ, γ ⟦X⟧ = ⟦Y⟧) ↔
          ∃ τ ∈ 𝔗, Carries τ (B + ofForm g hA P X.1) (B + ofForm g hA P Y.1) := by
  have h0 (X : {a // R.IsCritical a}) : toForm g hA (B + ofForm g hA P X.1 - B) = X.1 := by
    rw [add_sub_cancel_left, toForm_ofForm g hA P X.2.1.2]
  have hc (X : {a // R.IsCritical a}) : P.IsConnection (B + ofForm g hA P X.1) :=
    isConnection_add hB (isOneForm_ofForm g ho hA hB X.2.1.1)
  have hX (X : {a // R.IsCritical a}) : B + ofForm g hA P X.1 ∈ criticalForms g π L :=
    (isCritical_toForm_iff g ho hA hB hR (hc X)).1 ((h0 X).symm ▸ X.2)
  have hY {C : FrameOneForm A} (hC : C ∈ criticalForms g π L) :
      ∃ Y : {a // R.IsCritical a}, B + ofForm g hA P Y.1 = C :=
    ⟨⟨_, (isCritical_toForm_iff g ho hA hB hR hC.1).2 hC⟩, by
      rw [ofForm_toForm g hA (isOneForm_sub hC.1 hB), add_sub_cancel]⟩
  have he (X Y : {a // R.IsCritical a}) : (quaternionBundle g ho hA hB).IsGaugeEquivalent
      (toForm g hA (B + ofForm g hA P X.1 - B)) (toForm g hA (B + ofForm g hA P Y.1 - B)) ↔
        R.criticalSetoid X Y := by
    rw [h0, h0]
    rfl
  have hG {X Y : {a // R.IsCritical a}} (hXY : R.criticalSetoid X Y) :=
    exists_isBundleIso_of_isGaugeEquivalent g ho hA hB (hc X) (hc Y) ((he X Y).2 hXY)
  refine exists_subgroup_of_rel (s := R.criticalSetoid) (T := 𝔗)
    (r := fun τ X Y => Carries τ (B + ofForm g hA P X.1) (B + ofForm g hA P Y.1))
    (fun τ hτ X => ?_) (fun τ hτ σ hσ => ⟨_, h.mul_mem hσ hτ, fun {_ _ _} h1 h2 => ?_⟩)
    (fun τ hτ {X X' Y Y'} h1 h2 h3 => ?_) (fun τ hτ {X Y Z} h1 h2 => ?_) ?_ (fun {X Y} hXY => ?_)
    (fun τ hτ {X Y} h1 hXY Z W h2 => ?_)
  · obtain ⟨Y, hY⟩ := hY (((h.keeps hτ).mem_criticalSet_iff (h.isBundleIso hτ) (hc X)).2 (hX X))
    exact ⟨Y, hY ▸ carries_carriedForm (h.isBundleIso hτ)⟩
  · exact BifoldConnection.carries_trans (h.isBundleIso hτ).1 (h.isBundleIso hσ).1 h1 h2
  · exact (he Y Y').1 (isGaugeEquivalent_of_carries_of_carries (h.isBundleIso hτ)
      (h.isBundleIso (h.star_mem hτ)) (hc X) (hc X') (hc Y) (hc Y') h1 h2 ((he X X').2 h3))
  · exact (he X Z).1 (isGaugeEquivalent_of_carries g ho hA hB (h.isBundleIso hτ) (hc X) (hc Z)
      h1 h2)
  · obtain ⟨σ, hσ, -, h1, h2⟩ := exists_isBundleIso_of_isGaugeEquivalent g ho hA hB hB hB (.refl _)
    exact ⟨σ, h.mem_of_isCompatible hσ h1, fun X Y h3 => (he X Y).1 (h2 _ _ (hc X) (hc Y) h3)⟩
  · obtain ⟨σ, hσ, h1, h2, -⟩ := hG hXY
    exact ⟨σ, h.mem_of_isCompatible hσ h2, h1⟩
  · obtain ⟨σ, hσ, h3, h4, h5⟩ := hG hXY
    have h6 := h.star_mem (h.mem_of_isCompatible hσ h4)
    have h7 := h.eq_one (h.mul_mem h6 hτ) (hX X) (BifoldConnection.carries_trans
      (h.isBundleIso hτ).1 (h.isBundleIso h6).1 h1 (BifoldConnection.carries_symm hσ.1 hσ.2.1 h3))
    refine (he Z W).1 (h5 _ _ (hc Z) (hc W) (carries_congr (fun i x hx => ?_) h2))
    rw [← one_mul (τ i x), ← mul_star_of_isRotation (hσ.2.1 i x hx), mul_assoc, h7 i x hx, mul_one]

end FurtherProofs.Orbifold.Official
