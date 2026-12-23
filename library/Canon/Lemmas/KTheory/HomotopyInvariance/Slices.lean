/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.HomotopyInvariance.MoritaNaturality
import Canon.Lemmas.KTheory.HomotopyInvariance.Pullback

/-!
# Twisted classes on a homotopy

A class in the twisted `K`-theory of the product of a space with the unit interval, for the twisting
that a homotopy pulls back, is determined by its restriction to the beginning of the homotopy.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.twistedMap_eq_of_homotopy`: homotopic maps.
* `KTheory.CompactOperatorBundle.injective_twistedMap_start`: the restriction to the beginning.
-/

noncomputable section

open Topology FurtherNotions.TwistedDegree

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section homotopy

variable {G G' X Y H P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G' Y] [ContinuousSMul G' Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G' Q] {φ : G' →ₜ* G}
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G' Y H Q}

/-- Equal maps of twistings pull classes back to the same classes. -/
theorem IsBundleMap.twistedMap_congr {f f' : Y → Along φ X} {F F' : Q → Along φ P}
    (hF : IsBundleMap σ (τ.along φ) f F) (h : IsProperMap f)
    (hF' : IsBundleMap σ (τ.along φ) f' F') (h' : IsProperMap f') (e : f = f') (e' : F = F')
    (x : τ.twistedK) : hF.twistedMap h x = hF'.twistedMap h' x := by
  subst e e'
  rfl

/-- **Homotopic maps of twistings pull classes back to the same classes.** -/
theorem IsBundleMap.twistedMap_eq_of_homotopy {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {f : T → Y → Along φ X} {F : T → Q → Along φ P}
    (hF : ∀ t, IsBundleMap σ (τ.along φ) (f t) (F t)) (h : ∀ t, IsProperMap (f t))
    (hf : IsProperMap fun q : Y × T => f q.2 q.1) (hc : Continuous fun q : Q × T => F q.2 q.1)
    (s t : T) (x : τ.twistedK) : (hF s).twistedMap (h s) x = (hF t).twistedMap (h t) x := by
  have hb (t) := isBundleMapAlong_out (hF t)
  have hB : IsBundleMapAlong φ.toMonoidHom (σ.prodSpace (WithTrivialAction G' T)) τ
      (fun q => (f q.2.out q.1).out) (fun q => (F q.2.out q.1).out) :=
    ⟨hc, fun q => (hF _).proj_map q.1, fun q u => (hF _).map_act q.1 u,
      fun g q => (hF _).map_smul g q.1⟩
  have e := AlgAction.k0Map_eq_of_homotopy (fun t => (hb t).pullback (h t))
    (fun a => continuous_fibreSection (hB.pullback hf a)) (fun t =>
      (hb t).isEquivariant_pullback φ.continuous (h t)) s t
  let u := τ.twistedKEquiv.symm x
  have hu (t) : (hF t).k0Map (h t) x.1 = _ :=
    (k0Map_eq_pullClass _ _ x.1).trans <|
      (congrArg ((hb t).pullClass (h t) φ.continuous)
        (congrArg Subtype.val (τ.twistedKEquiv.apply_symm_apply x))).symm.trans
          ((hb t).pullClass_coe (h t) φ.continuous u)
  refine Subtype.ext ((hu s).trans (Eq.trans ?_ (hu t).symm))
  exact congrArg (fun ψ => (σ.twistedKEquiv (ψ (τ.sectionsAction.k0Restrict _ φ.continuous u)) :
    equivariantK0 σ.action)) e

end homotopy

variable {G X Y H P Q : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]

/-- The copy of a space over a point of the interval. -/
def slice (G X : Type) [Group G] [TopologicalSpace X] [MulAction G X] (s : unitInterval) :
    EquivariantMap G X (X × WithTrivialAction G unitInterval) :=
  ⟨⟨fun x => (x, .mk s), continuous_id.prodMk continuous_const⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] [ContinuousSMul G X] in
/-- It is closed. -/
theorem isProperMap_intervalSlice (s : unitInterval) : IsProperMap (slice G X s).1 := by
  refine IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft _, ?_⟩
  have : Set.range (slice G X s).1 = Prod.snd ⁻¹' {WithTrivialAction.mk s} := by
    ext ⟨x, t⟩
    simp [slice, eq_comm]
  exact this ▸ isClosed_singleton.preimage continuous_snd

variable (σ : CompactOperatorBundle G X H Q)

/-- The copy of a twisting. -/
theorem isBundleMap_slice (s : unitInterval) :
    IsBundleMap σ (σ.prodSpace (WithTrivialAction G unitInterval)) (slice G X s).1
      fun p => (p, .mk s) :=
  ⟨continuous_id.prodMk continuous_const, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The copy of a twisting, along the identity of the group. -/
theorem isBundleMap_slice_along (s : unitInterval) :
    IsBundleMap σ ((σ.prodSpace (WithTrivialAction G unitInterval)).along (.id G)) (slice G X s).1
      fun p => (p, .mk s) :=
  ⟨continuous_id.prodMk continuous_const, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The projection of the product with the interval. -/
theorem isBundleMap_fst_along :
    IsBundleMap (σ.prodSpace (WithTrivialAction G unitInterval)) (σ.along (.id G)) Prod.fst
      Prod.fst :=
  ⟨continuous_fst, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

omit [Group G] [TopologicalSpace G] [MulAction G X] [ContinuousSMul G X] in
/-- The projection is proper. -/
theorem isProperMap_fst_interval :
    IsProperMap (Prod.fst : X × WithTrivialAction G unitInterval → X) :=
  have : CompactSpace (WithTrivialAction G unitInterval) := compactSpace_Icc (0 : ℝ) 1
  isProperMap_fst_of_compactSpace

variable [IsTopologicalGroup G] [CompactSpace G]

/-- A class on the base, pulled back to the product with the interval and restricted to a copy. -/
theorem twistedMap_slice_fst (s : unitInterval) (x : σ.twistedK) :
    (σ.isBundleMap_slice_along s).twistedMap (isProperMap_intervalSlice s)
      (σ.isBundleMap_fst_along.twistedMap isProperMap_fst_interval x) = x :=
  Subtype.ext ((k0Map_k0Map σ.isBundleMap_fst_along isProperMap_fst_interval
    (σ.isBundleMap_slice_along s) (isProperMap_intervalSlice s) x.1).trans (k0Map_id _ x.1))

/-- **A class on the product with the interval is the pull-back of its restriction** to the
beginning. -/
theorem twistedMap_fst_slice (z : (σ.prodSpace (WithTrivialAction G unitInterval)).twistedK) :
    σ.isBundleMap_fst_along.twistedMap isProperMap_fst_interval
      ((σ.isBundleMap_slice_along 0).twistedMap (isProperMap_intervalSlice 0) z) = z := by
  have : CompactSpace (WithTrivialAction G unitInterval) := compactSpace_Icc (0 : ℝ) 1
  have hm : Continuous fun q : unitInterval × unitInterval => q.2 * q.1 :=
    continuous_snd.mul continuous_fst
  replace hm : Continuous fun q : WithTrivialAction G unitInterval × unitInterval =>
    (.mk (q.2 * q.1.out) : WithTrivialAction G unitInterval) := hm
  have hF (t : unitInterval) : IsBundleMap (σ.prodSpace (WithTrivialAction G unitInterval))
      ((σ.prodSpace (WithTrivialAction G unitInterval)).along (.id G))
      (fun v => (v.1, .mk (t * v.2.out)))
      fun p => (p.1, .mk (t * p.2.out)) :=
    ⟨continuous_fst.prodMk (hm.comp (continuous_snd.prodMk continuous_const)), fun _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩
  have h (t : unitInterval) : IsProperMap fun v : X × WithTrivialAction G unitInterval =>
      (v.1, (.mk (t * v.2.out) : WithTrivialAction G unitInterval)) :=
    isProperMap_id.prodMap (hm.comp (continuous_id.prodMk continuous_const)).isProperMap
  have hf : IsProperMap fun q : (X × WithTrivialAction G unitInterval) × unitInterval =>
      (q.1.1, (.mk (q.2 * q.1.2.out) : WithTrivialAction G unitInterval)) :=
    (isProperMap_id.prodMap hm.isProperMap).comp (Homeomorph.prodAssoc _ _ _).isProperMap
  have e := IsBundleMap.twistedMap_eq_of_homotopy hF h hf
    ((continuous_fst.comp continuous_fst).prodMk
      (hm.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) 0 1 z
  have hid : IsBundleMap (σ.prodSpace (WithTrivialAction G unitInterval))
      ((σ.prodSpace (WithTrivialAction G unitInterval)).along (.id G)) (Along.mk _)
      (Along.mk _) := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e₁ : (hF 1).twistedMap (h 1) z = z :=
    ((hF 1).twistedMap_congr (h 1) hid isProperMap_id
      (funext fun v => Prod.ext rfl (congrArg WithTrivialAction.mk (one_mul v.2.out)))
      (funext fun p => Prod.ext rfl (congrArg WithTrivialAction.mk (one_mul p.2.out))) z).trans
      (Subtype.ext (k0Map_id hid z.1))
  have e₀ : (hF 0).twistedMap (h 0) z = σ.isBundleMap_fst_along.twistedMap isProperMap_fst_interval
      ((σ.isBundleMap_slice_along 0).twistedMap (isProperMap_intervalSlice 0) z) :=
    ((hF 0).twistedMap_congr (h 0)
      (isBundleMap_comp (σ.isBundleMap_slice_along 0) σ.isBundleMap_fst_along)
      ((isProperMap_intervalSlice 0).comp isProperMap_fst_interval)
      (funext fun v => Prod.ext rfl (congrArg WithTrivialAction.mk (zero_mul v.2.out)))
      (funext fun p => Prod.ext rfl (congrArg WithTrivialAction.mk (zero_mul p.2.out))) z).trans
      (Subtype.ext (k0Map_k0Map (σ.isBundleMap_slice_along 0) (isProperMap_intervalSlice 0)
        σ.isBundleMap_fst_along isProperMap_fst_interval z.1)).symm
  exact e₀.symm.trans (e.trans e₁)

section start

variable {P₀ : Type} [TopologicalSpace P₀] [MulAction G P₀] [ContinuousSMul G Y]
  (τ : CompactOperatorBundle G Y H P) {f₀ f₁ : EquivariantMap G X Y} (F : f₀.1.Homotopy f₁.1)
  (hF : ∀ (g : G) t x, F (t, g • x) = g • F (t, x))

omit [TopologicalSpace G] [ContinuousSMul G X] [IsTopologicalGroup G] [CompactSpace G]
  [ContinuousSMul G Y] in
/-- An equivariant homotopy as a map from the product with the interval. -/
def homotopyMap : EquivariantMap G (X × WithTrivialAction G unitInterval) Y :=
  ⟨F.toContinuousMap.comp ⟨fun z => (z.2.out, z.1), continuous_snd.prodMk continuous_fst⟩,
    fun g z => hF g z.2.out z.1⟩

omit [IsTopologicalGroup G] [CompactSpace G] in
variable {τ} in
/-- The beginning of a homotopy, as a map to the twisting that the homotopy pulls back. -/
theorem isBundleMap_start {τ₀ : CompactOperatorBundle G X H P₀} {F₀ : P₀ → P}
    (h₀ : IsBundleMap τ₀ τ f₀.1 F₀) :
    IsBundleMap τ₀ ((τ.pullback (homotopyMap F hF)).along (.id G)) (slice G X 0).1 fun q =>
      ⟨((τ₀.proj q, .mk 0), F₀ q), (F.apply_zero _).trans (h₀.proj_map q).symm⟩ where
  continuous_map := ((τ₀.continuous_proj.prodMk continuous_const).prodMk
    h₀.continuous_map).subtype_mk _
  proj_map _ := rfl
  map_act q u := Subtype.ext (Prod.ext (Prod.ext (τ₀.proj_act q u) rfl) (h₀.map_act q u))
  map_smul g q := Subtype.ext (Prod.ext (Prod.ext (τ₀.proj_smul g q) rfl) (h₀.map_smul g q))

/-- **A twisted class on a homotopy is determined by its restriction** to the beginning. -/
theorem injective_twistedMap_start [T2Space X] [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X]
    {τ₀ : CompactOperatorBundle G X H P₀} {F₀ : P₀ → P} (h₀ : IsBundleMap τ₀ τ f₀.1 F₀) :
    Function.Injective ((isBundleMap_start F hF h₀).twistedMap (isProperMap_intervalSlice 0)) := by
  have : CompactSpace (WithTrivialAction G unitInterval) := compactSpace_Icc (0 : ℝ) 1
  have : T2Space (WithTrivialAction G unitInterval) := inferInstanceAs (T2Space unitInterval)
  let k : EquivariantMap G (X × WithTrivialAction G unitInterval) Y :=
    ⟨f₀.1.comp ⟨Prod.fst, continuous_fst⟩, fun g z => f₀.2 g z.1⟩
  let K : k.1.Homotopy (homotopyMap F hF).1 :=
    { toFun := fun z => F (z.1 * z.2.2.out, z.2.1)
      continuous_toFun := F.continuous.comp ((continuous_fst.mul (M := unitInterval)
        (continuous_snd.comp continuous_snd)).prodMk (continuous_fst.comp continuous_snd))
      map_zero_left := fun z => (congrArg (fun s => F (s, z.1)) (zero_mul z.2.out)).trans
        (F.apply_zero z.1)
      map_one_left := fun z => congrArg (fun s => F (s, z.1)) (one_mul z.2.out) }
  obtain ⟨e⟩ := τ.nonempty_moritaEquivalence_pullback_of_homotopy K fun g t z => hF g _ z.1
  let i : EquivariantMap G (X × WithTrivialAction G unitInterval)
    (X × WithTrivialAction G unitInterval) := ⟨.id _, fun _ _ => rfl⟩
  have h₁ : IsBundleMap (τ₀.prodSpace (WithTrivialAction G unitInterval)) (τ.pullback k) i.1
      fun p => ⟨((τ₀.proj p.1, p.2), F₀ p.1), (h₀.proj_map p.1).symm⟩ :=
    { continuous_map := (((τ₀.continuous_proj.comp continuous_fst).prodMk continuous_snd).prodMk
        (h₀.continuous_map.comp continuous_fst)).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun p u => Subtype.ext (Prod.ext (Prod.ext (τ₀.proj_act p.1 u) rfl)
        (h₀.map_act p.1 u))
      map_smul := fun g p => Subtype.ext (Prod.ext (Prod.ext (τ₀.proj_smul g p.1) rfl)
        (h₀.map_smul g p.1)) }
  have h₂ : IsBundleMap (τ.pullback (homotopyMap F hF)) (τ.pullback (homotopyMap F hF)) i.1 id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₃ := isBundleMap_start F hF h₀
  have h := (e.pullbackAlong h₁ h₂).equiv_pullbackAlong (τ₀.isBundleMap_slice 0)
    ⟨h₃.continuous_map, h₃.proj_map, h₃.map_act, h₃.map_smul⟩ (isProperMap_intervalSlice 0)
    (τ₀.isBundleMap_slice_along 0) h₃
  intro z z' hz
  obtain ⟨y, rfl⟩ := (e.pullbackAlong h₁ h₂).equiv.surjective z
  obtain ⟨y', rfl⟩ := (e.pullbackAlong h₁ h₂).equiv.surjective z'
  have hy := AddEquiv.injective _ ((h y).trans (hz.trans (h y').symm))
  rw [← τ₀.twistedMap_fst_slice y, hy, τ₀.twistedMap_fst_slice y']

end start

section contraction

variable {H' P' Q₀ R : Type} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
  [Nontrivial H'] [TopologicalSpace P'] [MulAction G P'] [TopologicalSpace Q₀] [MulAction G Q₀]
  [TopologicalSpace R] [MulAction G R] {σ : CompactOperatorBundle G X H Q}
  {τ : CompactOperatorBundle G X H' P'}
  {ρ : CompactOperatorBundle G (X × WithTrivialAction G unitInterval) H' R}
  {ρ₀ : CompactOperatorBundle G X H' Q₀}
  {c : EquivariantMap G (X × WithTrivialAction G unitInterval) X}
  {S : Q × WithTrivialAction G unitInterval → Q} {T : R → P'}
  (hS : IsBundleMap (σ.prodSpace (WithTrivialAction G unitInterval)) σ c.1 S)
  (hT : IsBundleMap ρ τ c.1 T)

/-- The class over a contraction that a Morita equivalence makes from a class, restricted to a copy
of the space. -/
theorem MoritaEquivalence.twistedMap_slice_equiv (θ : MoritaEquivalence σ τ) (s : unitInterval)
    {F : Q₀ → R} (hF : IsBundleMap ρ₀ (ρ.along (.id G)) (slice G X s).1 F)
    {n : EquivariantMap G X X} {S₀ : Q → Q} {T₀ : Q₀ → P'} (h₁ : IsBundleMap σ σ n.1 S₀)
    (h₂ : IsBundleMap ρ₀ τ n.1 T₀)
    (e₁ : ∀ q, S (q, .mk s) = S₀ q) (e₂ : ∀ q, T (F q) = T₀ q) (z : σ.twistedK) :
    hF.twistedMap (isProperMap_intervalSlice s) ((θ.pullbackAlong hS hT).equiv
      (σ.isBundleMap_fst_along.twistedMap isProperMap_fst_interval z)) =
        (θ.pullbackAlong h₁ h₂).equiv z := by
  have hF' : IsBundleMap ρ₀ ρ (slice G X s).1 F :=
    ⟨hF.continuous_map, hF.proj_map, hF.map_act, hF.map_smul⟩
  have h := (θ.pullbackAlong hS hT).equiv_pullbackAlong (σ.isBundleMap_slice s) hF'
    (isProperMap_intervalSlice s) (σ.isBundleMap_slice_along s) hF
    (σ.isBundleMap_fst_along.twistedMap isProperMap_fst_interval z)
  rw [σ.twistedMap_slice_fst s z, θ.equiv_pullbackAlong_pullbackAlong hS hT (σ.isBundleMap_slice s)
    hF' h₁ h₂ e₁ e₂] at h
  exact h.symm

include hS hT in
/-- **Morita equivalences that agree at the beginning of a contraction** agree at its end. -/
theorem MoritaEquivalence.equiv_eq_of_contraction {θ θ' : MoritaEquivalence σ τ} {F : Q₀ → R}
    (hF : IsBundleMap ρ₀ (ρ.along (.id G)) (slice G X 0).1 F)
    (hi : Function.Injective (hF.twistedMap (isProperMap_intervalSlice 0))) {E : P' → R}
    (hE : IsBundleMap τ (ρ.along (.id G)) (slice G X 1).1 E) (hS₁ : ∀ q, S (q, .mk 1) = q)
    (hT₁ : ∀ q, T (E q) = q) {n : EquivariantMap G X X} {S₀ : Q → Q} {T₀ : Q₀ → P'}
    (h₁ : IsBundleMap σ σ n.1 S₀) (h₂ : IsBundleMap ρ₀ τ n.1 T₀) (e₁ : ∀ q, S (q, .mk 0) = S₀ q)
    (e₂ : ∀ q, T (F q) = T₀ q) {z : σ.twistedK}
    (h : (θ.pullbackAlong h₁ h₂).equiv z = (θ'.pullbackAlong h₁ h₂).equiv z) :
    θ.equiv z = θ'.equiv z := by
  let i : EquivariantMap G X X := ⟨.id _, fun _ _ => rfl⟩
  have i₁ : IsBundleMap σ σ i.1 id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have i₂ : IsBundleMap τ τ i.1 id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have key (θ : MoritaEquivalence σ τ) := θ.twistedMap_slice_equiv hS hT 1 hE i₁ i₂ hS₁ hT₁ z
  have h₀ := hi ((θ.twistedMap_slice_equiv hS hT 0 hF h₁ h₂ e₁ e₂ z).trans
    (h.trans (θ'.twistedMap_slice_equiv hS hT 0 hF h₁ h₂ e₁ e₂ z).symm))
  have h₃ := key θ
  rw [h₀, key θ', θ.equiv_pullbackAlong_id, θ'.equiv_pullbackAlong_id] at h₃
  exact h₃.symm

end contraction

end KTheory.CompactOperatorBundle
