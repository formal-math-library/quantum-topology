/-
Every side of a based manifold is the side of a vertex.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Assembly
import Canon.Lemmas.FurtherTheory.FloerNaturality.Steps.Proofs.VertexSide
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.SideVertex.Proofs.SideStage
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Edge

/-!
# Every side carries a vertex

A side of a based manifold whose frontier has positive genus carries a diagram with the given
basepoint, and an isotopy of its circles makes it strongly admissible for a given structure. On a
side bounded by a sphere the diagram without circles is admissible. With a generic path either
diagram is a vertex.

## Main results

* `FloerAnalysis.FloerVertex.exists_side_eq`: the vertex.
-/

open Set Function Topology Canon FloerAnalysis FloerAnalysis.MOV HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SideVertex

section Sphere

variable {M : Canon.ClosedOrientedManifold 3} {N : SplittingNode M} {U : Set M.carrier}

/-- The collar of a middle surface meets the low side in its negative half. -/
private theorem collar_mem_lowSide (N : SplittingNode M) (p : N.middle.surface.carrier) (t : ℝ) :
    N.middle.collar (p, t) ∈ N.middle.lowSide ↔ t < 0 := by
  have hnot := N.middle.range_eq.le (mem_range_self (p, t))
  constructor
  · rintro (h | ⟨⟨q, s⟩, hs, e⟩)
    · exact absurd (Or.inl h) hnot
    · have hst : s = t := congrArg Prod.snd (N.middle.injective e)
      rw [← hst]
      first
        | exact hs
        | exact hs.2
  · intro ht
    first
      | exact Or.inr ⟨(p, t), ht, rfl⟩
      | exact Or.inr ⟨(p, t), ⟨trivial, ht⟩, rfl⟩

/-- A set that flows move to another is moved there by a diffeomorphism. -/
private theorem exists_diffeomorph_image {A : Set M.carrier} (hU : IsFlowMovable 3 A U) :
    ∃ D : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier, D '' A = U := by
  have hU' : Relation.ReflTransGen _ A U := hU
  clear hU
  induction hU' with
  | refl => exact ⟨Diffeomorph.refl _ _ _, image_id _⟩
  | tail _ h ih =>
    obtain ⟨D, rfl⟩ := ih
    obtain ⟨ψ, Y, hY, hψ, rfl⟩ := h
    have h0 : ∀ x, ψ 0 x = x := by
      first
        | exact hψ.zero
        | exact hψ.map_zero
        | (obtain ⟨h1, h2⟩ := hψ
           first
             | exact h1
             | exact fun x => congrFun h1 x
             | exact h2.1
             | assumption)
    have hadd : ∀ s t x, ψ (s + t) x = ψ s (ψ t x) := by
      first
        | exact hψ.add hY
        | exact hψ.add
        | exact hψ.map_add hY
        | exact hψ.map_add
        | (obtain ⟨h1, h2⟩ := hψ
           first
             | exact h2.1
             | exact h2.2.1
             | assumption)
    have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        (fun z : ℝ × M.carrier => ψ z.1 z.2) := by
      first
        | exact hψ.contMDiff hY
        | exact hψ.contMDiff
        | exact hψ.contMDiff_uncurry hY
        | (obtain ⟨h1, h2⟩ := hψ
           first
             | exact h1
             | exact h2.1
             | assumption)
    let E : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier :=
      { toFun := ψ 1
        invFun := ψ (-1)
        left_inv := fun x => by rw [← hadd, neg_add_cancel, h0]
        right_inv := fun x => by rw [← hadd, add_neg_cancel, h0]
        contMDiff_toFun := hc.comp ((contMDiff_const (c := (1 : ℝ))).prodMk contMDiff_id)
        contMDiff_invFun := hc.comp ((contMDiff_const (c := (-1 : ℝ))).prodMk contMDiff_id) }
    exact ⟨D.trans E, image_comp (ψ 1) D A⟩

/-- The frontier of a side has a collar that meets the side in its negative half. -/
private theorem exists_collar (hU : IsFlowMovable 3 N.middle.lowSide U) :
    ∃ C : N.middle.surface.carrier × ℝ → M.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
      (∀ p t, C (p, t) ∈ U ↔ t < 0) ∧ range (Diag.level C) = frontier U := by
  obtain ⟨hsm, hmid⟩ := Bridge.Stable.isSmoothHeegaardSplitting_of_isFlowMovable hU
  have hconn := (Bridge.isHeegaardSplitting_of_smooth hsm).isConnected_inter.isPreconnected
  have := N.middle.connectedSpace
  obtain ⟨C, hC, hinj, hlow⟩ : ∃ C : N.middle.surface.carrier × ℝ → M.carrier,
      IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
      ∀ p t, C (p, t) ∈ U ↔ t < 0 := by
    obtain ⟨D, hD⟩ := exists_diffeomorph_image hU
    refine ⟨D ∘ N.middle.collar, D.isLocalDiffeomorph.comp N.middle.isLocalDiffeomorph,
      D.injective.comp N.middle.injective, fun p t => ?_⟩
    rw [← hD]
    exact D.injective.mem_set_image.trans (collar_mem_lowSide N p t)
  have hcont : Continuous C := hC.contMDiff.continuous
  have hopen : IsOpenMap C := hC.isOpenMap
  have hsub : ∀ p, C (p, 0) ∈ closure U ∩ Uᶜ := fun p => by
    have h0 : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
      rw [closure_Iio]
      exact le_refl (0 : ℝ)
    exact ⟨map_mem_closure (f := fun t : ℝ => C (p, t))
      (hcont.comp (continuous_const.prodMk continuous_id)) h0 fun t ht => (hlow p t).2 ht,
      fun h => lt_irrefl _ ((hlow p 0).1 h)⟩
  have hlevel : IsCompact (range fun p => C (p, 0)) :=
    isCompact_range (hcont.comp (continuous_id.prodMk continuous_const))
  have hmem : ∀ q t, C (q, t) ∈ closure U ∩ Uᶜ → t = 0 := fun q t hx => by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · exact absurd ((hlow q t).2 ht) hx.2
    · exact ht
    · obtain ⟨y, ⟨⟨a, b⟩, hb, rfl⟩, hy⟩ := mem_closure_iff.1 hx.1
        (C '' {z | 0 < z.2}) (hopen _ (isOpen_lt continuous_const continuous_snd))
        ⟨(q, t), ht, rfl⟩
      exact absurd ((hlow a b).1 hy) (lt_asymm hb)
  refine ⟨C, hC, hinj, hlow, Eq.trans ?_ hmid⟩
  change (range fun p => C (p, 0)) = closure U ∩ Uᶜ
  refine Subset.antisymm (range_subset_iff.2 hsub) fun x hx => ?_
  by_contra hxr
  obtain ⟨p₀⟩ : Nonempty N.middle.surface.carrier := inferInstance
  obtain ⟨y, hy, ⟨⟨q, t⟩, rfl⟩, hyr⟩ := hconn (range C) (range fun p => C (p, 0))ᶜ
    hopen.isOpen_range hlevel.isClosed.isOpen_compl
    (fun z _ => by
      by_cases hz : z ∈ range fun p => C (p, 0)
      · obtain ⟨p, rfl⟩ := hz
        exact Or.inl ⟨(p, 0), rfl⟩
      · exact Or.inr hz)
    ⟨C (p₀, 0), hsub p₀, ⟨(p₀, 0), rfl⟩⟩ ⟨x, hx, hxr⟩
  have ht := hmem q t hy
  subst ht
  exact hyr ⟨q, rfl⟩

/-- **The diagram without circles.** Outside a side bounded by a sphere is the upper body of a
diagram of genus zero, with the basepoint at any given point of the sphere. -/
theorem exists_sphereDiagram (hU : IsFlowMovable 3 N.middle.lowSide U) (hg : N.genus = 0)
    {w : M.carrier} (hw : w ∈ frontier U) :
    ∃ D : AnalyticDiagram (Manifold.Orientation.ofOther M.orientation), D.genus = 0 ∧
      D.upperBody = Uᶜ ∧ D.inclusion D.basepoint = w := by
  obtain ⟨C, hC, hinj, hlow, hr⟩ := exists_collar hU
  obtain ⟨hsm, hmid⟩ := Bridge.Stable.isSmoothHeegaardSplitting_of_isFlowMovable hU
  have := N.middle.connectedSpace
  obtain ⟨oX, hoX⟩ := Diag.exists_orientation_preserves_collar
    (Manifold.Orientation.ofOther N.middle.surface.orientation)
    (Manifold.Orientation.ofOther M.orientation) hC
  obtain ⟨x₀, rfl⟩ := hr.ge hw
  have hS : closure U ∩ Uᶜ = range (Diag.level C) := hmid.trans hr.symm
  have hempty : ∀ c : Fin (0 + 1 - 1) → Circle → M.carrier, Manifold3.circleSet c = ∅ := fun c =>
    iUnion_of_empty (ι := Fin 0) _
  have hcomp : ∀ c : Fin (0 + 1 - 1) → Circle → M.carrier,
      ∀ x ∈ (closure U ∩ Uᶜ) \ Manifold3.circleSet c, ∃! i : Fin 1,
        (Diag.level C ∘ fun _ : Fin 1 => x₀) i ∈
          connectedComponentIn ((closure U ∩ Uᶜ) \ Manifold3.circleSet c) x := fun c x hx => by
    rw [hempty, sdiff_empty, hS] at hx ⊢
    exact ⟨0, (isPreconnected_range (hC.contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).subset_connectedComponentIn hx subset_rfl ⟨x₀, rfl⟩,
      fun j _ => Subsingleton.elim j 0⟩
  have h : Diag.IsSmoothDiagram (Manifold.Orientation.ofOther M.orientation) 0 1 oX C (closure U) Uᶜ
      (fun i : Fin 0 => i.elim0) (fun i : Fin 0 => i.elim0) fun _ => x₀ :=
    { isOfType := hg ▸ isOfType_middle N
      isLocalDiffeomorph := hC
      injective := hinj
      preserves := hoX
      mem_fst_iff := fun p t => by
        rw [closure_eq_self_union_frontier, ← hr, mem_union, hlow, le_iff_lt_or_eq]
        exact or_congr Iff.rfl ⟨fun ⟨q, hq⟩ => (congrArg Prod.snd (hinj hq)).symm,
          fun ht => ⟨p, congrArg C (Prod.ext rfl ht.symm)⟩⟩
      mem_snd_iff := fun p t => (not_congr (hlow p t)).trans not_lt
      range_eq := hS.symm
      lower_isSmoothEmbedding := fun i => i.elim0
      upper_isSmoothEmbedding := fun i => i.elim0
      exists_chart := fun i => i.elim0
      isPointed :=
        { isHeegaardSplitting := hg ▸ Bridge.isHeegaardSplitting_of_smooth hsm
          lower_isEmbedding := fun i => i.elim0
          upper_isEmbedding := fun i => i.elim0
          lower_subset := fun i => i.elim0
          upper_subset := fun i => i.elim0
          lower_disjoint := fun i => i.elim0
          upper_disjoint := fun i => i.elim0
          lower_bounds := fun i => i.elim0
          upper_bounds := fun i => i.elim0
          transverse := fun p hp => by simp [hempty] at hp
          basepoint_pos := one_pos
          basepoint_injective := fun i j _ => Subsingleton.elim i j
          basepoint_mem := fun i => by
            rw [hempty, union_empty, sdiff_empty, hS]
            exact mem_range_self x₀
          lower_component := hcomp _
          upper_component := hcomp _ } }
  obtain ⟨D, hD, hQ, -⟩ := h.exists_analyticDiagram_over
  exact ⟨D, hD, hQ (fun _ _ H' _ _ z => H' = Uᶜ ∧ z = Diag.level C x₀) ⟨rfl, rfl⟩⟩

end Sphere

/-- **Strong admissibility.** An isotopy of the circles of a stage at a side makes it strongly
admissible for a given structure, with the same side and basepoint. -/
theorem exists_stronglyAdmissible {X : BasedThreeManifold} (s : X.SpinClass)
    {A : Stage X.toClosed} (hA : IsSide A.side) {w : X.carrier} (hw : A.IsAtPoint w) :
    ∃ B : Stage X.toClosed, B.IsStronglyAdmissibleFor X.orientation s ∧ B.side = A.side ∧
      B.IsAtPoint w := by
  have hself := Stage.isSystemPair_self A
  obtain ⟨b, -, h, -, hP, -⟩ :=
    (Stage.hasPartners_isStronglyAdmissibleFor X.orientation s).upper A hA A.diagram.lower
    A.diagram.lower A.diagram.upper finite_empty rfl (by simpa using hself.lower)
    (by simpa using hself.lower) (by simpa using hself.upper)
    A.boundsIn_lower A.boundsIn_lower A.boundsIn_upper
  exact ⟨h.stage, hP, rfl, hw⟩

end FurtherProofs.SideVertex

namespace FloerAnalysis.FloerVertex

open FurtherTheory.FloerNaturality FurtherProofs.SideVertex

/-- **Every side carries a vertex.** -/
theorem exists_side_eq {X : BasedThreeManifold} (U : BasedSide X) (f : Flavour) (s : X.SpinClass) :
    ∃ n : FloerVertex X f s, n.side = U := by
  suffices h : ∃ n : FloerVertex X f s, n.diagram.upperBody = U.carrierᶜ by
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    obtain ⟨V, hV, hw⟩ := U
    have : interior n.diagram.lowerBody = V := by
      rw [MOV.interior_fst_eq n.diagram.isDiagram.complexStructure.isHeegaardSplitting, hn,
        compl_compl]
    subst this
    rfl
  obtain ⟨g, hg, hs⟩ := U.exists_isSplittingSet
  obtain ⟨H, m, hm, -⟩ := IsSplittingSet.exists_middleSurface (M := X.toClosed) hg hs
  have hUo : IsOpen U.carrier := by
    obtain ⟨Z, h, hh, e⟩ := hs
    rw [← e]
    exact isOpen_lt hh.cut.contMDiff.continuous continuous_const
  have hside : IsFlowMovable 3 (SplittingNode.mk H m).middle.lowSide U.carrier := hm.symm
  obtain h0 | h0 := Nat.eq_zero_or_pos (SplittingNode.mk H m).genus
  · obtain ⟨D, hD, hup, hw⟩ := exists_sphereDiagram hside h0 U.mem_frontier
    have hc := D.isDiagram.complexStructure
    have : PreconnectedSpace D.Surface := ⟨hc.isEmbedding.isInducing.isPreconnected_image.1 (by
      rw [image_univ, hc.range_eq]
      exact hc.isHeegaardSplitting.isConnected_inter.isPreconnected)⟩
    obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D
    exact ⟨⟨D, J, hw, SphereVertices.isAdmissibleFor_of_genus_eq_zero D hD f s, hJ⟩, hup⟩
  · obtain ⟨A, hA, hw⟩ := exists_stage hside hUo h0 U.mem_frontier
    obtain ⟨B, hB, hBA, hBw⟩ := exists_stronglyAdmissible s (A := A) ⟨_, hA ▸ hside⟩ hw
    obtain ⟨n, hn, -⟩ := B.exists_vertex_over hB hBw f FloerTheory.GenericPaths.nonempty_genericPaths
    exact ⟨n, by rw [hn.upperBody_eq, hBA, hA]⟩

end FloerAnalysis.FloerVertex

end
