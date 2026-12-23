/-
The parts of a polar map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PolarSum
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Gluing

/-!
# The parts of a polar map

A union of components of a polar map that contains with one branch of a node the other is a polar
map.

## Main results

* `GromovWitten.PolarMap.exists_restrict`
-/

open Function Set Topology StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten

section Components

variable {n : ℕ} (C : NodalCurve n)

variable {C} in
/-- A locally constant function on the normalisation which has the same value at the two branches of
a node is one on the curve. -/
private theorem exists_continuous_glued {F : C.carrier → Bool} (hF : Continuous F)
    (hFn : ∀ z ∈ C.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y) :
    ∃ G : C.Glued → Bool, Continuous G ∧ ∀ x, G (Quot.mk _ x) = F x :=
  ⟨Quot.lift F fun x y ⟨k, hk⟩ => hFn s(x, y) ⟨k, by simp [hk]⟩ _ (Sym2.mem_mk_left _ _) _
    (Sym2.mem_mk_right _ _), continuous_quot_lift _ hF, fun _ => rfl⟩

/-- A nodal curve is connected if a locally constant function on its normalisation which has the
same value at the two branches of a node is constant. -/
theorem connectedSpace_glued_iff : ConnectedSpace C.Glued ↔ Nonempty C.carrier ∧
    ∀ F : C.carrier → Bool, Continuous F →
      (∀ z ∈ C.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y) → ∀ x y, F x = F y := by
  constructor
  · intro h
    refine ⟨h.toNonempty.elim fun x => ⟨x.out⟩, fun F hF hFn x y => ?_⟩
    obtain ⟨G, hG, hGF⟩ := exists_continuous_glued hF hFn
    rw [← hGF, ← hGF]
    exact PreconnectedSpace.constant inferInstance hG
  · rintro ⟨⟨x⟩, h⟩
    refine { toPreconnectedSpace := preconnectedSpace_of_forall_constant fun F hF p q => ?_
             toNonempty := ⟨Quot.mk _ x⟩ }
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    obtain ⟨y, rfl⟩ := Quot.exists_rep q
    refine h (fun x => F (Quot.mk _ x)) (hF.comp continuous_quot_mk) ?_ x y
    rintro _ ⟨k, rfl⟩ a ha b hb
    have he : F (Quot.mk _ (C.node k).1) = F (Quot.mk _ (C.node k).2) :=
      congrArg F (Quot.sound ⟨k, rfl⟩)
    rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
    exacts [rfl, he, he.symm, rfl]

/-- **The connected components of a nodal curve** are finitely many. -/
theorem exists_components : ∃ (a : ℕ) (V : C.carrier → Fin a), Continuous V ∧ Surjective V ∧
    (∀ z ∈ C.nodePairs, ∀ x ∈ z, ∀ y ∈ z, V x = V y) ∧
      ∀ F : C.carrier → Bool, Continuous F →
        (∀ z ∈ C.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y) → ∀ x y, V x = V y → F x = F y := by
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have hq : Continuous (Quot.mk _ : C.carrier → C.Glued) := continuous_quot_mk
  have : Finite (ConnectedComponents C.Glued) :=
    Finite.of_surjective hq.connectedComponentsMap fun K => by
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe K
      obtain ⟨x, rfl⟩ := Quot.exists_rep p
      exact ⟨ConnectedComponents.mk x, rfl⟩
  let E := Finite.equivFin (ConnectedComponents C.Glued)
  refine ⟨_, fun x => E (ConnectedComponents.mk (Quot.mk _ x)), ?_, fun v => ?_, ?_,
    fun F hF hFn x y hxy => ?_⟩
  · refine ((IsLocallyConstant.iff_exists_open _).2 fun x => ⟨connectedComponent x,
      isOpen_connectedComponent, mem_connectedComponent, fun y hy => ?_⟩).continuous
    exact congrArg (E ∘ hq.connectedComponentsMap) (ConnectedComponents.coe_eq_coe'.2 hy)
  · obtain ⟨p, hp⟩ := ConnectedComponents.surjective_coe (E.symm v)
    obtain ⟨x, rfl⟩ := Quot.exists_rep p
    exact ⟨x, E.eq_symm_apply.1 hp⟩
  · rintro _ ⟨k, rfl⟩ x hx y hy
    have he : (Quot.mk _ (C.node k).1 : C.Glued) = Quot.mk _ (C.node k).2 := Quot.sound ⟨k, rfl⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;>
      rcases Sym2.mem_iff.1 hy with rfl | rfl <;> simp [he]
  · obtain ⟨G, hG, hGF⟩ := exists_continuous_glued hF hFn
    rw [← hGF, ← hGF]
    exact isPreconnected_connectedComponent.constant hG.continuousOn
      (ConnectedComponents.coe_eq_coe'.1 (E.injective hxy)) mem_connectedComponent

end Components

namespace PolarMap

variable {N n : ℕ} {ν : Fin N → ℕ} {μ : Fin n → ℕ} (P : PolarMap ν)

/-- **A part of a polar map** is a polar map, if with one branch of a node it contains the other. -/
theorem exists_restrict {U : Set P.curve.carrier} (hU : IsClopen U)
    (hn : ∀ z ∈ P.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, x ∈ U → y ∈ U) {τ : Fin n → Fin N}
    (hτ : Injective τ) (hτU : ∀ k, P.curve.mark k ∈ U ↔ k ∈ range τ) (hμ : ∀ k, ν (τ k) = μ k) :
    ∃ (Q : PolarMap μ) (i : Q.curve.carrier → P.curve.carrier), MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧
      IsOpenEmbedding i ∧ range i = U ∧ (∀ x, P.toFun (i x) = Q.toFun x) ∧
        (∀ k, i (Q.curve.mark k) = P.curve.mark (τ k)) ∧
          Sym2.map i '' Q.curve.nodePairs = {z ∈ P.curve.nodePairs | ∀ x ∈ z, x ∈ U} := by
  let O : TopologicalSpace.Opens P.curve.carrier := ⟨U, hU.2⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 hU.1.isCompact
  let K := {k // (P.curve.node k).1 ∈ U}
  let en : Fin (Nat.card K) ≃ K := (Finite.equivFin K).symm
  have h2 (k : K) : (P.curve.node k).2 ∈ U :=
    hn _ ⟨k.1, rfl⟩ _ (Sym2.mem_mk_left _ _) _ (Sym2.mem_mk_right _ _) k.2
  have hbr (p : Fin (Nat.card K) × Bool) :
      (if p.2 then (⟨(P.curve.node (en p.1)).2, h2 (en p.1)⟩ : O)
      else ⟨(P.curve.node (en p.1)).1, (en p.1).2⟩).1 = P.curve.branch ((en p.1).1, p.2) := by
    obtain ⟨k, b⟩ := p
    cases b <;> rfl
  let C : NodalCurve n :=
    { carrier := O
      nodes := Nat.card K
      node := fun k => (⟨(P.curve.node (en k)).1, (en k).2⟩, ⟨(P.curve.node (en k)).2, h2 (en k)⟩)
      mark := fun k => ⟨P.curve.mark (τ k), (hτU _).2 (mem_range_self k)⟩
      injective_branch := fun p q h => by
        have h' := (hbr p).symm.trans ((congrArg Subtype.val h).trans (hbr q))
        obtain ⟨h₁, h₂⟩ := Prod.mk.inj (P.curve.injective_branch h')
        exact Prod.ext (en.injective (Subtype.ext h₁)) h₂
      injective_mark := fun k l h => hτ (P.curve.injective_mark (congrArg Subtype.val h))
      mark_ne_branch := fun i p h =>
        P.curve.mark_ne_branch _ ((en p.1).1, p.2) ((congrArg Subtype.val h).trans (hbr p)) }
  have hO : IsOpenEmbedding (Subtype.val : O → P.curve.carrier) :=
    O.isOpen.isOpenEmbedding_subtypeVal
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Subtype.val : O → P.curve.carrier) := fun x =>
    (contMDiff_subtype_val (n := (1 : WithTop ℕ∞))).mdifferentiableAt (by simp)
  refine ⟨{
    curve := C
    toFun := fun x => P.toFun x.1
    mdifferentiable := P.mdifferentiable.comp hd
    toFun_node := fun k => P.toFun_node (en k)
    toFun_eq_infty_iff := fun x => by
      rw [P.toFun_eq_infty_iff]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨l, rfl⟩ := (hτU k).1 (hk ▸ x.2)
        exact ⟨l, Subtype.ext hk⟩
      · rintro ⟨l, rfl⟩
        exact ⟨τ l, rfl⟩
    order_mark := fun k => by
      rw [← hμ, ← P.order_mark]
      exact order_comp_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_injOn isOpen_univ
        hd.mdifferentiableOn hO.injective.injOn (mem_univ (C.mark k)))
          fun x => chartInfty (P.toFun x) },
    Subtype.val, hd, hO, Subtype.range_val, fun _ => rfl, fun _ => rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨⟨(en k).1, rfl⟩, fun x hx => ?_⟩
    obtain ⟨y, -, rfl⟩ := Sym2.mem_map.1 hx
    exact y.2
  · rintro ⟨⟨k, rfl⟩, hz⟩
    refine ⟨_, ⟨en.symm ⟨k, hz _ (Sym2.mem_mk_left _ _)⟩, rfl⟩, ?_⟩
    simp [C]

/-- **A polar map is the disjoint union of its parts**: `V` is constant on the components and has
the same value at the two branches of a node. -/
theorem exists_isIso_sum {a : ℕ} {V : P.curve.carrier → Fin a} (hV : Continuous V)
    (hVn : ∀ z ∈ P.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, V x = V y) {m : Fin a → ℕ}
    {μ : ∀ v, Fin (m v) → ℕ} {σ : (Σ v, Fin (m v)) ≃ Fin N}
    (hσ : ∀ v i, V (P.curve.mark (σ ⟨v, i⟩)) = v) (hμ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i) :
    ∃ (Q : ∀ v, PolarMap (μ v))
      (e : RiemannSurface.Biholomorph (sum Q σ hμ).curve.carrier P.curve.carrier),
      (sum Q σ hμ).IsIso P e ∧ ∀ v x, V (e.toEquiv (inSum Q σ v x)) = v := by
  choose Q i hi hio hir hif him hin using fun v => P.exists_restrict (U := V ⁻¹' {v})
    ((isClopen_discrete {v}).preimage hV)
    (fun z hz x hx y hy hxv => (hVn z hz y hy x hx).trans hxv) (τ := fun i => σ ⟨v, i⟩)
    (fun k l h => eq_of_heq (Sigma.mk.inj_iff.1 (σ.injective h)).2) (fun k => by
      obtain ⟨⟨w, l⟩, rfl⟩ := σ.surjective k
      rw [mem_preimage, hσ, mem_singleton_iff]
      constructor
      · rintro rfl
        exact mem_range_self l
      · rintro ⟨k, hk⟩
        exact (congrArg Sigma.fst (σ.injective hk)).symm) (hμ v)
  have hiv (v x) : V (i v x) = v := (hir v).subset (mem_range_self x)
  have hb : Bijective fun p : Σ v, (Q v).curve.carrier => i p.1 p.2 := by
    refine ⟨?_, fun x => ?_⟩
    · rintro ⟨v, x⟩ ⟨w, y⟩ h
      obtain rfl : v = w := (hiv v x).symm.trans ((congrArg V h).trans (hiv w y))
      exact congrArg _ ((hio v).injective h)
    · obtain ⟨y, hy⟩ := (hir (V x)).superset rfl
      exact ⟨⟨_, y⟩, hy⟩
  obtain ⟨e, he⟩ : ∃ e : RiemannSurface.Biholomorph (sum Q σ hμ).curve.carrier P.curve.carrier,
      ∀ v, e.toEquiv ∘ inSum Q σ v = i v := by
    obtain ⟨e, he⟩ := exists_biholomorph_of_bijective (mdifferentiable_of_comp_sigmaMk hi)
      (isOpenEmbedding_of_partition hio hb.1) hb
    exact ⟨e, fun v => funext fun x => congrFun he ⟨v, x⟩⟩
  refine ⟨Q, e, ⟨?_, fun k => ?_, ?_⟩, fun v x => ?_⟩
  · have h (v) : Sym2.map e.toEquiv '' (Sym2.map (inSum Q σ v) '' (Q v).curve.nodePairs) =
        {z ∈ P.curve.nodePairs | ∀ x ∈ z, x ∈ V ⁻¹' {v}} := by
      rw [← image_comp, ← Sym2.map_comp, he, hin]
    rw [nodePairs_sumCurve, image_iUnion, iUnion_congr h]
    ext z
    simp only [mem_iUnion, mem_ofPred_eq, exists_and_left, and_iff_left_iff_imp]
    intro hz
    induction z using Sym2.ind with
    | h x y => exact ⟨V x, fun w hw => hVn _ hz w hw x (Sym2.mem_mk_left x y)⟩
  · obtain ⟨⟨v, l⟩, rfl⟩ := σ.surjective k
    rw [← him, ← he]
    exact congrArg e.toEquiv (mark_sumCurve Q σ v l)
  · rintro ⟨v, x⟩
    exact (congrArg P.toFun (congrFun (he v) x)).trans (hif v x)
  · exact (congrArg V (congrFun (he v) x)).trans (hiv v x)

variable {P} in
/-- The parts of a polar map are connected if they are its components. -/
theorem connectedSpace_part {a : ℕ} {V : P.curve.carrier → Fin a} (hVs : Surjective V)
    (hV : ∀ F : P.curve.carrier → Bool, Continuous F →
      (∀ z ∈ P.curve.nodePairs, ∀ x ∈ z, ∀ y ∈ z, F x = F y) → ∀ x y, V x = V y → F x = F y)
    {m : Fin a → ℕ} {μ : ∀ v, Fin (m v) → ℕ} {σ : (Σ v, Fin (m v)) ≃ Fin N}
    {hμ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i} {Q : ∀ v, PolarMap (μ v)}
    {e : RiemannSurface.Biholomorph (sum Q σ hμ).curve.carrier P.curve.carrier}
    (he : (sum Q σ hμ).IsIso P e) (hVe : ∀ v x, V (e.toEquiv (inSum Q σ v x)) = v) (v : Fin a) :
    ConnectedSpace (Q v).curve.Glued := by
  classical
  have hs (y) : ∃ w x, e.toEquiv (inSum Q σ w x) = y := by
    obtain ⟨⟨w, x⟩, rfl⟩ := e.toEquiv.surjective y
    exact ⟨w, x, rfl⟩
  refine (connectedSpace_glued_iff _).2 ⟨?_, fun F hF hFn x y => ?_⟩
  · obtain ⟨y, rfl⟩ := hVs v
    obtain ⟨w, x, rfl⟩ := hs y
    rw [hVe]
    exact ⟨x⟩
  let G : (sum Q σ hμ).curve.carrier → Bool := fun p => if h : p.1 = v then F (h ▸ p.2) else false
  have hG : Continuous G := continuous_sigma fun w => by
    by_cases h : w = v
    · subst h
      simpa [G] using hF
    · simpa [G, h] using continuous_const
  have hGv (x) : G (inSum Q σ v x) = F x := by simp [G, inSum]
  have hGw {w} (h : w ≠ v) (x) : G (inSum Q σ w x) = false := by simp [G, inSum, h]
  have h := hV (fun y => G (e.toEquiv.symm y)) (hG.comp e.mdifferentiable_invFun.continuous) ?_
    (e.toEquiv (inSum Q σ v x)) (e.toEquiv (inSum Q σ v y)) ((hVe v x).trans (hVe v y).symm)
  · simpa [hGv] using h
  · rw [← he.1, nodePairs_sumCurve]
    rintro _ ⟨z, hz, rfl⟩ x' hx' y' hy'
    obtain ⟨w, z, hzw, rfl⟩ := mem_iUnion.1 hz
    simp only [Sym2.mem_map] at hx' hy'
    obtain ⟨_, ⟨x', hx', rfl⟩, rfl⟩ := hx'
    obtain ⟨_, ⟨y', hy', rfl⟩, rfl⟩ := hy'
    simp only [Equiv.symm_apply_apply]
    by_cases h : w = v
    · subst h
      rw [hGv, hGv]
      exact hFn z hzw x' hx' y' hy'
    · rw [hGw h, hGw h]

end PolarMap

end GromovWitten
