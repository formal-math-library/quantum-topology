/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.FixedPoints
import Canon.Lemmas.FurtherProofs.PushForward.TorusAngles
import Canon.Lemmas.FurtherProofs.PushForward.TubeActions

/-!
# The fixed points in a tube of a surface

An element of a maximal torus that commutes with this torus alone fixes, among the connections of a
surface without incoming circles, those in the torus. So its fixed points in a tube of the surface
are a product of circles times a representation of the torus.

## Main definitions

* `KTheory.ConjugationTwisting.slotMul`: the multiplication of the matrices of the transports.

## Main results

* `KTheory.exists_fixedEmbedding`: the fixed points of an open part, in general.
* `KTheory.ConjugationTwisting.mem_range_anglesConnection`: the connections in the torus.
* `KTheory.ConjugationTwisting.exists_torusEmbedding`: the fixed points in a tube of a surface.
-/

noncomputable section

open Topology
open scoped Matrix.Norms.L2Operator

namespace KTheory

/-- **The fixed points of an open part.** An open equivariant embedding in the product of a space
and a representation gives one of the fixed points, for a compact space that stands for those of the
first factor, and with it the linear maps of the representation that translate it. -/
theorem exists_fixedEmbedding {Γ K M A Y U X V : Type*} [Group Γ] [TopologicalSpace Γ]
    [Group K] [IsMulCommutative K] [TopologicalSpace K] [Monoid M] [TopologicalSpace M]
    [TopologicalSpace A] [CompactSpace A] [MulAction K A] [TopologicalSpace Y] [T2Space Y]
    [MulAction Γ Y] [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [DistribMulAction Γ U]
    [SMulCommClass Γ ℝ U] [TopologicalSpace X] [MulAction Γ X] [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [DistribMulAction Γ V] [SMulCommClass Γ ℝ V]
    {S : EquivariantMap Γ (Y × U) (X × V)} (hS : IsOpenEmbedding S.1) {ψ : K →ₜ* Γ} {t : K}
    {c : A → Y} (hc : Continuous c) (hc' : Function.Injective c)
    (hk : ∀ k a, c (k • a) = ψ k • c a) (hct : ∀ y, ψ t • y = y ↔ y ∈ Set.range c)
    {r : M → A → A} {ρ : M →* (V →L[ℝ] V)} (hρ : Continuous fun q : M × V => ρ q.1 q.2)
    (hρk : ∀ s k v, ρ s (ψ k • v) = ψ k • ρ s v)
    (hρS : ∀ s a u, S.1 (c (r s a), u) = ((S.1 (c a, u)).1, ρ s (S.1 (c a, u)).2)) :
    ∃ (J : EquivariantMap K (A × fixedVectors U ψ.toMonoidHom t)
        (fixedPart (Along ψ X) t × fixedVectors V ψ.toMonoidHom t))
      (ρ' : M →* (fixedVectors V ψ.toMonoidHom t →L[ℝ] fixedVectors V ψ.toMonoidHom t)),
      IsOpenEmbedding J.1 ∧
      (Continuous fun q : M × fixedVectors V ψ.toMonoidHom t => ρ' q.1 q.2) ∧
      (∀ s (k : K) v, ρ' s (k • v) = k • ρ' s v) ∧
      (∀ s a w, J.1 (r s a, w) = ((J.1 (a, w)).1, ρ' s (J.1 (a, w)).2)) ∧
      (∀ q, (fixedVal (J.1 q).1, (J.1 q).2.1) = S.1 (c q.1, q.2.1)) ∧
      ∀ z : fixedPart (Along ψ X) t × fixedVectors V ψ.toMonoidHom t,
        (fixedVal z.1, z.2.1) ∈ Set.range S.1 → z ∈ Set.range J.1 := by
  have h1 : ∀ a (u : fixedVectors U ψ.toMonoidHom t), ψ t • S.1 (c a, u.1) = S.1 (c a, u.1) :=
    fun a u => (S.2 (ψ t) (c a, u.1)).symm.trans
      (congrArg S.1 (Prod.ext ((hct _).2 ⟨a, rfl⟩) (show ψ t • u.1 = u.1 from u.2)))
  let J : EquivariantMap K (A × fixedVectors U ψ.toMonoidHom t)
      (fixedPart (Along ψ X) t × fixedVectors V ψ.toMonoidHom t) :=
    ⟨⟨fun q => (⟨Along.mk ψ (S.1 (c q.1, q.2.1)).1, congrArg Prod.fst (h1 q.1 q.2)⟩,
        ⟨(S.1 (c q.1, q.2.1)).2, congrArg Prod.snd (h1 q.1 q.2)⟩), by
      have h2 : Continuous fun q : A × fixedVectors U ψ.toMonoidHom t => S.1 (c q.1, q.2.1) :=
        S.1.continuous.comp ((hc.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
      exact ((continuous_fst.comp h2).subtype_mk _).prodMk
        ((continuous_snd.comp h2).subtype_mk _)⟩, fun k q => by
      have h2 : S.1 (c (k • q.1), ψ k • q.2.1) = ψ k • S.1 (c q.1, q.2.1) :=
        (congrArg (fun y => S.1 (y, ψ k • q.2.1)) (hk k q.1)).trans (S.2 (ψ k) (c q.1, q.2.1))
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h2)) (Subtype.ext (congrArg Prod.snd h2))⟩
  let F : fixedPart (Along ψ X) t × fixedVectors V ψ.toMonoidHom t → X × V := fun z =>
    (fixedVal z.1, z.2.1)
  have hF : IsEmbedding F := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have hr : ∀ z, F z ∈ Set.range S.1 → z ∈ Set.range J.1 := by
    rintro z ⟨⟨y, u⟩, h⟩
    have h2 : ψ t • (y, u) = (y, u) := hS.injective <| (S.2 (ψ t) (y, u)).trans <| by
      rw [h]
      exact Prod.ext z.1.2 z.2.2
    obtain ⟨a, rfl⟩ := (hct y).1 (congrArg Prod.fst h2)
    exact ⟨(a, ⟨u, congrArg Prod.snd h2⟩), hF.injective h⟩
  have hρc : Continuous fun q : M × fixedVectors V ψ.toMonoidHom t => ρ q.1 q.2.1 :=
    hρ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let ρ' : M → fixedVectors V ψ.toMonoidHom t →L[ℝ] fixedVectors V ψ.toMonoidHom t := fun s =>
    { toFun := fun v => ⟨ρ s v.1, (hρk s t v.1).symm.trans (congrArg (ρ s) v.2)⟩
      map_add' := fun v w => Subtype.ext (map_add (ρ s) v.1 w.1)
      map_smul' := fun c v => Subtype.ext (map_smul (ρ s) c v.1)
      cont := (hρc.comp (continuous_const.prodMk continuous_id)).subtype_mk _ }
  refine ⟨J, ⟨⟨ρ', ContinuousLinearMap.ext fun v => Subtype.ext (congrArg (· v.1) (map_one ρ))⟩,
    fun s s' => ContinuousLinearMap.ext fun v => Subtype.ext (congrArg (· v.1) (map_mul ρ s s'))⟩,
    ⟨.of_comp J.1.continuous hF.continuous (hS.isEmbedding.comp
      ((hc.isClosedEmbedding hc').isEmbedding.prodMap IsEmbedding.subtypeVal)), ?_⟩,
    hρc.subtype_mk _, fun s k v => Subtype.ext (hρk s k v.1),
    fun s a w => hF.injective (hρS s a w.1), fun _ => rfl, hr⟩
  rw [show Set.range J.1 = F ⁻¹' Set.range S.1 from Set.Subset.antisymm
    (Set.range_subset_iff.2 fun q => ⟨(c q.1, q.2.1), rfl⟩) hr]
  exact hS.isOpen_range.preimage hF.continuous

namespace ConjugationTwisting

/-- The first outgoing holonomy, if the transports along the handles commute, and those to the
outgoing circles do with the holonomies there. -/
theorem SurfaceConnection.headHolonomy_of_commute {G : Type*} [Group G] {g p m : ℕ}
    {x : SurfaceConnection G g p m}
    (h₁ : ∀ i, Commute (x.transport (.inl (.inl i))) (x.transport (.inl (.inr i))))
    (h₂ : ∀ k, Commute (x.transport (.inr (.inr k))) (x.tailHolonomy k)) :
    x.headHolonomy = ((List.ofFn fun j : Fin p => (x.transport (.inr (.inl j)))⁻¹).prod)⁻¹ *
      ((List.ofFn x.tailHolonomy).prod)⁻¹ := by
  have h3 : (List.ofFn fun i : Fin g => x.transport (.inl (.inl i)) * x.transport (.inl (.inr i)) *
      (x.transport (.inl (.inl i)))⁻¹ * (x.transport (.inl (.inr i)))⁻¹).prod = 1 :=
    List.prod_eq_one fun y hy => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
      simp only [(h₁ i).eq, mul_inv_cancel_right, mul_inv_cancel]
  simp only [headHolonomy, h3, one_mul, (h₂ _).eq, mul_inv_cancel_right]

section frame

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ} {ι L : Type} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : LieStrata.IsCompactFrame (matrixSubmonoid G) φ b θ)

/-- The connections in the torus are those whose transports and holonomies are in it. -/
theorem mem_range_anglesConnection {y : SurfaceConnection G g 0 m} :
    y ∈ Set.range (anglesConnection (g := g) (m := m) hF) ↔
      (∀ s, y.transport s ∈ hF.torusGroup) ∧ ∀ k, y.tailHolonomy k ∈ hF.torusGroup := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun s => ?_, fun k => hF.torusElement_mem _⟩
    rcases s with (i | i) | i | k
    exacts [hF.torusElement_mem _, hF.torusElement_mem _, i.elim0, hF.torusElement_mem _]
  · rintro ⟨h1, h2⟩
    choose u hu using h1
    choose v hv using h2
    refine ⟨torusPoint _ _ (fun e => Sum.elim (fun i => u (.inl (.inl i)) e.2)
      (fun k => u (.inr (.inr k)) e.2) e.1) (fun e => Sum.elim (fun i => u (.inl (.inr i)) e.2)
        (fun k => v k e.2) e.1), ?_⟩
    rw [(anglesConnection_torusPoint hF).2.2]
    refine Prod.ext (funext fun s => ?_) (funext fun k => hv k)
    rcases s with (i | i) | i | k
    exacts [hu _, hu _, i.elim0, hu _]

variable (g p m) in
/-- The torus elements of the transports `a_i` and `δ_k` with given coordinates on the circle. -/
def slotHom : ((Fin g ⊕ Fin m) × ι → Circle) →* (SurfaceSlot g p m → G) where
  toFun s := Sum.elim (Sum.elim (fun i => hF.circleHom fun q => s (.inl i, q)) fun _ => 1)
    (Sum.elim (fun _ => 1) fun k => hF.circleHom fun q => s (.inr k, q))
  map_one' := funext fun i => by
    rcases i with (i | i) | i | i
    exacts [map_one hF.circleHom, rfl, rfl, map_one hF.circleHom]
  map_mul' s s' := funext fun i => by
    rcases i with (i | i) | i | i
    exacts [map_mul hF.circleHom _ _, (mul_one 1).symm, (mul_one 1).symm,
      map_mul hF.circleHom _ _]

/-- They depend continuously on the coordinates. -/
theorem continuous_slotHom : Continuous (slotHom g p m hF) := by
  have h : ∀ e, Continuous fun s : (Fin g ⊕ Fin m) × ι → Circle =>
      hF.circleHom fun q => s (e, q) := fun e =>
    hF.continuous_circleHom.comp (continuous_pi fun q => continuous_apply _)
  refine continuous_pi fun i => ?_
  rcases i with (i | i) | i | i
  exacts [h _, continuous_const, continuous_const, h _]

/-- They are in the torus. -/
theorem slotHom_mem (s : (Fin g ⊕ Fin m) × ι → Circle) (i : SurfaceSlot g p m) :
    slotHom g p m hF s i ∈ hF.torusGroup := by
  rcases i with (i | i) | i | i
  exacts [hF.torusElement_mem _, one_mem _, one_mem _, hF.torusElement_mem _]

end frame

section matrices

open FurtherProofs.PushForward in
attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ}

/-- The multiplication of the matrices of the transports from the right. -/
def slotMul (E : SurfaceSlot g p m → G) (v : TargetNormal G g p m d) : TargetNormal G g p m d :=
  (fun s => MatrixConj.mk (v.1.out s * toMatrix G (E s)), v.2)

/-- It is continuous. -/
theorem continuous_slotMul : Continuous fun q : (SurfaceSlot g p m → G) × TargetNormal G g p m d =>
    slotMul q.1 q.2 := by
  have h : Continuous fun q : (SurfaceSlot g p m → G) × (SurfaceSlot g p m → Matrix n n ℂ) =>
      fun s => q.2 s * toMatrix G (q.1 s) := continuous_pi fun s =>
    ((continuous_apply s).comp continuous_snd).mul (continuous_subtype_val.comp
      (continuous_subtype_val.comp ((continuous_apply s).comp continuous_fst)))
  exact (h.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)

/-- A tubular embedding of a surface multiplies these matrices as the transports. -/
theorem IsSurfaceTube.apply_eq {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1}
    (h : IsSurfaceTube π j hj) {x x' : SurfaceConnection G g p m} {E : SurfaceSlot g p m → G}
    (h₁ : x'.headHolonomy = x.headHolonomy) (h₂ : x'.tailHolonomy = x.tailHolonomy)
    (h₃ : ∀ s, x'.transport s = x.transport s * E s)
    (e : WithTrivialAction (Fin (m + 1) → G) (Fin p → EuclideanSpace ℝ (Fin d)))
    (w : SourceNormal G g p m d) :
    j.1 ((x', e), w) = ((j.1 ((x, e), w)).1, slotMul E (j.1 ((x, e), w)).2) := by
  obtain ⟨-, -, f, f₀, -, -, -, hf⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := hf ((x', e), w)
  obtain ⟨b1, b2, b3, b4⟩ := hf ((x, e), w)
  refine Prod.ext (funext fun i => Prod.ext ?_ ((a3 i).trans (b3 i).symm))
    (Prod.ext (funext fun s => ?_) (Prod.ext (funext fun s => (a4 s).2.1.trans (b4 s).2.1.symm)
      (funext fun s => (a4 s).2.2.trans (b4 s).2.2.symm)))
  · refine Fin.cases ?_ (fun k => ?_) i
    · refine toMatrix_injective (a1.trans (.trans ?_ b1.symm))
      rw [h₁]
    · exact (a2 k).trans ((congrFun h₂ k).trans (b2 k).symm)
  · refine (a4 s).1.trans (.trans ?_ (congrArg (· * toMatrix G (E s)) (b4 s).1.symm))
    exact (congrArg _ (congrArg (toMatrix G) (h₃ s))).trans (Matrix.mul_assoc _ _ _).symm

/-- It is additive. -/
theorem slotMul_add (E : SurfaceSlot g p m → G) (v w : TargetNormal G g p m d) :
    slotMul E (v + w) = slotMul E v + slotMul E w :=
  Prod.ext (funext fun s => add_mul (v.1.out s) (w.1.out s) (toMatrix G (E s))) rfl

/-- It is linear. -/
theorem slotMul_smul (E : SurfaceSlot g p m → G) (c : ℝ) (v : TargetNormal G g p m d) :
    slotMul E (c • v) = c • slotMul E v :=
  Prod.ext (funext fun s => smul_mul_assoc c (v.1.out s) (toMatrix G (E s))) rfl

/-- The unit acts trivially. -/
theorem slotMul_one (v : TargetNormal G g p m d) : slotMul 1 v = v :=
  Prod.ext (funext fun s => mul_one (v.1.out s)) rfl

/-- Products act in the opposite order. -/
theorem slotMul_mul (E E' : SurfaceSlot g p m → G) (v : TargetNormal G g p m d) :
    slotMul (E * E') v = slotMul E' (slotMul E v) :=
  Prod.ext (funext fun s => (mul_assoc (v.1.out s) (toMatrix G (E s)) (toMatrix G (E' s))).symm) rfl

/-- Gauge transformations that commute with the elements commute with the multiplication. -/
theorem slotMul_smul_of_commute {E : SurfaceSlot g p m → G} {u : Fin (m + 1) → G}
    (h : ∀ s, Commute (E s) (u (slotEnd s))) (v : TargetNormal G g p m d) :
    slotMul E (u • v) = u • slotMul E v := by
  refine Prod.ext (funext fun s => ?_) rfl
  have h1 : star (toMatrix G (u (slotEnd s))) * toMatrix G (E s) =
      toMatrix G (E s) * star (toMatrix G (u (slotEnd s))) :=
    congrArg (toMatrix G) (h s).inv_right.eq.symm
  change toMatrix G (u 0) * v.1.out s * star (toMatrix G (u (slotEnd s))) * toMatrix G (E s) =
    toMatrix G (u 0) * (v.1.out s * toMatrix G (E s)) * star (toMatrix G (u (slotEnd s)))
  simp only [mul_assoc, h1]

/-- A commutative group acts by these multiplications. -/
def slotMulHom {S : Type*} [CommGroup S] (E : S →* (SurfaceSlot g p m → G)) :
    S →* (TargetNormal G g p m d →L[ℝ] TargetNormal G g p m d) where
  toFun s :=
    { toFun := slotMul (E s)
      map_add' := slotMul_add (E s)
      map_smul' := slotMul_smul (E s)
      cont := continuous_slotMul.comp (continuous_const.prodMk continuous_id) }
  map_one' := ContinuousLinearMap.ext fun v => show slotMul (E 1) v = v by
    rw [map_one, slotMul_one]
  map_mul' s s' := ContinuousLinearMap.ext fun v =>
    show slotMul (E (s * s')) v = slotMul (E s) (slotMul (E s') v) by
      rw [mul_comm, map_mul, slotMul_mul]

end matrices

section tube

open FurtherProofs.PushForward in
attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction tubeAction incomingTubeAction tubeSMul circlesSMul
  connectionSMul sourceSMul targetSMul incomingTubeSMul t2Space_connection

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {g p m d : ℕ} {ι L : Type} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}

/-- In a tube of a surface the matrices of the transports are multiplied as these are, if the
transports along the handles commute, and those to the outgoing circles do with the holonomies. -/
theorem IsSurfaceTube.surfaceTube_eq {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1}
    (h : IsSurfaceTube π j hj) (ε : ℝ) {T : Subgroup G} [IsMulCommutative T]
    {x x' : SurfaceConnection G g 0 m} {E : SurfaceSlot g p m → G}
    (hx : (∀ s, x.transport s ∈ T) ∧ ∀ k, x.tailHolonomy k ∈ T)
    (hx' : (∀ s, x'.transport s ∈ T) ∧ ∀ k, x'.tailHolonomy k ∈ T)
    (h₁ : x'.tailHolonomy = x.tailHolonomy)
    (h₂ : ∀ i, x'.transport (.inl i) = x.transport (.inl i) * E (.inl i))
    (h₃ : ∀ i, E (.inr (.inl i)) = 1)
    (h₄ : ∀ k, x'.transport (.inr (.inr k)) = x.transport (.inr (.inr k)) * E (.inr (.inr k)))
    (v : IncomingTube G p m d × SourceNormal G g p m d) :
    (surfaceTube p ε j).1 (x', v) =
      (((surfaceTube p ε j).1 (x, v)).1, slotMul E ((surfaceTube p ε j).1 (x, v)).2) := by
  have hT : ∀ {a b : G}, a ∈ T → b ∈ T → Commute a b := fun {a b} ha hb =>
    congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : T) ⟨b, hb⟩)
  have h5 : ∀ {y : SurfaceConnection G g 0 m}, (∀ s, y.transport s ∈ T) ∧
      (∀ k, y.tailHolonomy k ∈ T) → ((fillIncoming ε).1 (y, v.1)).1.headHolonomy =
        ((List.ofFn fun i => (((circlesTube G d ε p).1 v.1.out i).1.out)⁻¹).prod)⁻¹ *
          ((List.ofFn y.tailHolonomy).prod)⁻¹ := fun {y} hy =>
    SurfaceConnection.headHolonomy_of_commute (fun i => hT (hy.1 _) (hy.1 _))
      fun k => hT (hy.1 _) (hy.2 _)
  refine h.apply_eq (x := ((fillIncoming ε).1 (x, v.1)).1) (x' := ((fillIncoming ε).1 (x', v.1)).1)
    ((h5 hx').trans (.trans (congrArg _ (congrArg (fun f => ((List.ofFn f).prod)⁻¹) h₁))
      (h5 hx).symm)) h₁ (fun i => ?_) _ v.2
  rcases i with i | i | i
  exacts [h₂ _, ((congrArg _ (h₃ i)).trans (mul_one _)).symm, h₄ _]

-- the search for the actions passes through the instances of matrices
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- **The fixed points of a regular element of the torus in a tube of a surface** are a product of
tori times a representation. The translations of the first torus are linear maps of the target. -/
theorem exists_torusEmbedding (hF : LieStrata.IsCompactFrame (matrixSubmonoid G) φ b θ)
    [IsMulCommutative hF.torusGroup] {t : hF.torusGroup}
    (ht : ∀ u : G, Commute u t.1 → u ∈ hF.torusGroup) {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    {j : EquivariantMap (Fin (m + 1) → G) (SuspendedConnection G g p m d × SourceNormal G g p m d)
      (CirclePower G d (m + 1) × TargetNormal G g p m d)} {hj : IsOpenEmbedding j.1}
    (h : IsSurfaceTube π j hj) {ε : ℝ} (hJ : IsOpenEmbedding (surfaceTube p ε j).1) :
    ∃ (J : EquivariantMap hF.torusGroup
        (TorusPair hF.torusGroup ((Fin g ⊕ Fin m) × ι) × FixedSource g p m d hF.torusGroup t)
        (FixedCircles m d hF.torusGroup t × FixedTarget g p m d hF.torusGroup t))
      (ρ : ((Fin g ⊕ Fin m) × ι → Circle) →* (FixedTarget g p m d hF.torusGroup t →L[ℝ]
        FixedTarget g p m d hF.torusGroup t)), IsOpenEmbedding J.1 ∧
      (Continuous fun q : ((Fin g ⊕ Fin m) × ι → Circle) × FixedTarget g p m d hF.torusGroup t =>
        ρ q.1 q.2) ∧
      (∀ s (k : hF.torusGroup) v, ρ s (k • v) = k • ρ s v) ∧
      (∀ s x₁ x₂ w, J.1 (WithTrivialAction.mk (s * x₁, x₂), w) =
        ((J.1 (WithTrivialAction.mk (x₁, x₂), w)).1,
          ρ s (J.1 (WithTrivialAction.mk (x₁, x₂), w)).2)) ∧
      (∀ q, ((fixedVal (J.1 q).1, (J.1 q).2.1) :
        CirclePower G d (m + 1) × TargetNormal G g p m d) =
          (surfaceTube p ε j).1 (anglesConnection hF q.1, q.2.1)) ∧
      (∀ z : FixedCircles m d hF.torusGroup t × FixedTarget g p m d hF.torusGroup t,
        (fixedVal z.1, z.2.1) ∈ Set.range (surfaceTube p ε j).1 → z ∈ Set.range J.1) ∧
      ∀ (k : hF.torusGroup) (z : FixedCircles m d hF.torusGroup t), k • z = z := by
  have hcomm : ∀ {u : G} (k : hF.torusGroup), u ∈ hF.torusGroup → k.1 * u * k.1⁻¹ = u :=
    fun {u} k hu => by rw [(hF.commute_of_mem_torusGroup k.2 hu).eq, mul_inv_cancel_right]
  have hreg : ∀ {u : G}, t.1 * u * t.1⁻¹ = u → u ∈ hF.torusGroup := fun {u} hu =>
    ht u (mul_inv_eq_iff_eq_mul.1 hu).symm
  have hfix : ∀ (k : hF.torusGroup) {y : SurfaceConnection G g 0 m},
      y ∈ Set.range (anglesConnection (g := g) (m := m) hF) →
        subgroupDiagonal m hF.torusGroup k • y = y := fun k {y} hy => by
    have hy := (mem_range_anglesConnection hF).1 hy
    exact Prod.ext (funext fun s => hcomm k (hy.1 s)) (funext fun i => hcomm k (hy.2 i))
  have hct : ∀ y : SurfaceConnection G g 0 m, subgroupDiagonal m hF.torusGroup t • y = y ↔
      y ∈ Set.range (anglesConnection (g := g) (m := m) hF) := fun y =>
    ⟨fun hy => (mem_range_anglesConnection hF).2
      ⟨fun s => hreg (congrFun (congrArg Prod.fst hy) s),
        fun i => hreg (congrFun (congrArg Prod.snd hy) i)⟩, hfix t⟩
  have hT := anglesConnection_torusPoint (g := g) (m := m) hF
  have h2 : ∀ (s x : (Fin g ⊕ Fin m) × ι → Circle) e, (hF.circleHom fun q => (s * x) (e, q)) =
      (hF.circleHom fun q => x (e, q)) * hF.circleHom fun q => s (e, q) := fun s x e => by
    rw [← map_mul, mul_comm s x]
    rfl
  have hJ' := exists_fixedEmbedding (U := IncomingTube G p m d × SourceNormal G g p m d)
    (X := CirclePower G d (m + 1)) (V := TargetNormal G g p m d)
    (ψ := subgroupDiagonal m hF.torusGroup) (t := t) hJ hT.1 hT.2.1
    (fun k a => (hfix k ⟨a, rfl⟩).symm) hct
    (r := fun s a => WithTrivialAction.mk (s * a.out.1, a.out.2))
    (ρ := slotMulHom (d := d) (slotHom g p m hF))
    (continuous_slotMul.comp ((continuous_slotHom hF).prodMap continuous_id))
    (fun s k v => slotMul_smul_of_commute
      (fun i => hF.commute_of_mem_torusGroup (slotHom_mem hF s i) k.2) v)
    fun s a => h.surfaceTube_eq ε (T := hF.torusGroup) (E := slotHom g p m hF s)
      ((mem_range_anglesConnection hF).1 ⟨_, rfl⟩) ((mem_range_anglesConnection hF).1 ⟨_, rfl⟩) rfl
      (by rintro (i | i); exacts [h2 _ _ _, (mul_one _).symm]) (fun _ => rfl) (fun _ => h2 _ _ _)
  obtain ⟨J, ρ, h1, h2, h3, h4, h5, h6⟩ := hJ'
  exact ⟨J, ρ, h1, h2, h3, fun s x₁ x₂ w => h4 s (WithTrivialAction.mk (x₁, x₂)) w, h5, h6,
    fun k z => Subtype.ext (funext fun i =>
      Prod.ext (hcomm k (hreg (congrArg Prod.fst (congrFun z.2 i)))) rfl)⟩

end tube

end ConjugationTwisting

end KTheory
