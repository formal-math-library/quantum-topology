/-
Two diagrams on one surface that follow one frame are joined by moves that carry the classes.
-/
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageSurface
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.DataEdges
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.TriangleEdges
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Proofs.WoundRound
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.SmallPosition
import Canon.Lemmas.FurtherProofs.ContactClass.Windows.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneSide

/-!
# Diagrams that follow one frame

Let the circles of two diagrams on one Heegaard surface follow one frame and have room off its
windows.  Then moves on the surface join the diagrams whose maps carry the classes on the
generators with a point in each of the windows to such classes: the circles are wound off the
windows, and the domains of discs and triangles do not leave the windows.

## Main definitions

* `FurtherProofs.ContactClass.following D Z Ψ ζ`: curves in the manifold that follow a frame.

## Main results

* `FurtherProofs.ContactClass.reflTransGen_leadsAlong`: the moves.
-/

open Set Function Filter Relation FloerAnalysis FloerAnalysis.MOV HeegaardFloer Manifold3
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open Complex (I)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*}

/-- The sets of curves in the manifold that follow the frame on the surface of the diagram `D` in
the direction `ζ` and have room off its windows. -/
def following (D : AnalyticDiagram X.orientation) (Z : Set D.Surface)
    (Ψ : κ → OpenPartialHomeomorph D.Surface ℂ) (ζ : ℂ) : Set (Set (Set X.carrier)) :=
  {T | FollowsFreely Z Ψ ζ (preimage D.inclusion '' T)}

section Surface

variable {D : AnalyticDiagram X.orientation} {Z : Set D.Surface}
  {Ψ : κ → OpenPartialHomeomorph D.Surface ℂ} {ζ : ℂ} {S : Type*} [TopologicalSpace S]

/-- Curves on another surface at the same place follow the carried frame. -/
theorem mem_following_iff (e : D.Surface ≃ₜ S) {ι : S → X.carrier} (hι : Injective ι)
    (he : ∀ x, ι (e x) = D.inclusion x) {m : ℕ} (c : Fin m → Circle → S) :
    (range fun i => range (ι ∘ c i)) ∈ following D Z Ψ ζ ↔
      FollowsFreely (e '' Z) (fun j => carriedWindow e (Ψ j)) ζ (range fun i => range (c i)) := by
  rw [following, mem_ofPred_eq, ← followsFreely_map_iff e, ← range_comp, ← range_comp]
  suffices h : (image e ∘ preimage D.inclusion ∘ fun i => range (ι ∘ c i)) =
      fun i => range (c i) by rw [h]
  funext i
  rw [comp_apply, comp_apply, show D.inclusion = ι ∘ e from funext fun x => (he x).symm,
    preimage_comp, range_comp, hι.preimage_image, e.surjective.image_preimage]

end Surface

section Stage

variable {n : FloerVertex X Flavour.hat s} {Z : Set n.diagram.Surface}
  {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ} {A : Stage X.toClosed}

/-- The surface of a vertex is that of the stages at its place. -/
theorem exists_diffeomorph_stage (hg : 0 < n.diagram.genus) (hside : IsSide A.side)
    (hH : closure A.side = n.diagram.lowerBody) :
    ∃ φ : n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface,
      IsOrientationPreservingOn φ univ ∧ ∀ x, A.map (φ x) = n.diagram.inclusion x := by
  have h : (n.stage hg).side = A.side := by
    show interior n.diagram.lowerBody = A.side
    rw [← hH, interior_fst_eq (A.isComplexHeegaardDiagram hside).isPointed.isHeegaardSplitting,
      compl_compl]
  exact exists_diffeomorph_of_isPlaced_isSide hside (h ▸ (n.stage hg).placed) A.placed

variable [Finite κ]

/-- The basepoint of a stage is in the carried set. -/
private theorem range_subset (hZ : n.diagram.basepoint ∈ Z)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) {φ : n.diagram.Surface → A.diagram.Surface}
    (he : ∀ x, A.map (φ x) = n.diagram.inclusion x) : range A.diagram.w ⊆ φ '' Z := fun x hx => by
  refine ⟨_, hZ, A.placed.isEmbedding.injective ?_⟩
  rw [he, n.inclusion_basepoint]
  exact (hw.le ⟨x, hx, rfl⟩).symm

/-- **Systems are wound so that they follow the frame still.** -/
theorem hasWoundSystems_following (hg : 0 < n.diagram.genus) (hside : IsSide A.side)
    (hH : closure A.side = n.diagram.lowerBody) (hw : A.map '' range A.diagram.w = {X.basepoint})
    (hΨ : IsFrame Z Ψ) (hZ : n.diagram.basepoint ∈ Z) {ζ ζ' : ℂ} (hζ : ‖ζ‖ = 1) :
    HasWoundSystems A Flavour.hat s (following n.diagram Z Ψ ζ) (following n.diagram Z Ψ ζ') := by
  obtain ⟨φ, hφ, he⟩ := exists_diffeomorph_stage hg hside hH
  have key := fun ζ => mem_following_iff (Z := Z) (Ψ := Ψ) (ζ := ζ) φ.toHomeomorph
    A.placed.isEmbedding.injective he (m := A.diagram.d)
  intro avoid hfin hwa β hβ hβp m α hα P hP
  obtain ⟨β', h1, h2, h3, h4, h5⟩ := ((key ζ β).1 hβp).exists_isWoundRound hside hw hfin hwa
    (hΨ.map hφ) (range_subset hZ hw he) hζ hβ (fun k => (hα k).1) (fun k => by
      have h : Disjoint (φ '' Z) (⋃₀ range fun i => range (α k i)) := (hα k).2.elim
        (fun h => ((key ζ _).1 h).disjoint) fun h => ((key ζ' _).1 h).disjoint
      rwa [sUnion_range] at h) hP Flavour.hat s
  exact ⟨β', (key ζ β').2 h5, h1, h2, h3, h4⟩

/-- **Crossings come into general position** by moves after which the circles follow the frame. -/
theorem hasGeneralPosition_following (hg : 0 < n.diagram.genus) (hside : IsSide A.side)
    (hH : closure A.side = n.diagram.lowerBody) (hΨ : IsFrame Z Ψ) :
    HasGeneralPosition A (following n.diagram Z Ψ 1) (following n.diagram Z Ψ I) := by
  obtain ⟨φ, hφ, he⟩ := exists_diffeomorph_stage hg hside hH
  have key := fun ζ => mem_following_iff (Z := Z) (Ψ := Ψ) (ζ := ζ) φ.toHomeomorph
    A.placed.isEmbedding.injective he (m := A.diagram.d)
  have hΨ' := hΨ.map hφ
  intro a b ha hb hap hbq hfin O hO hsub
  have hS : Surface.IsOfType A.diagram.Surface A.diagram.d 0 0 := by
    have h := A.diagram.isOfType
    have e := A.d_eq_genus_add_one_sub_one
    rwa [show A.diagram.genus = A.diagram.d by omega] at h
  have := A.diagram.isOfType.compactSpace
  have := A.diagram.isOfType.connectedSpace
  have ha' := (key 1 a).1 hap
  have hb' := (key I b).1 hbq
  have hZa : Disjoint (φ '' Z) (circleSet a) := by
    have h := ha'.disjoint
    rwa [sUnion_range] at h
  obtain ⟨m, e, hsm, hsm', h0, hfix, hea, hfreq⟩ := exists_family_isInGeneralPosition
    (MarkedSurface.refl A.diagram.Surface) hS ha.isSmoothEmbedding ha.disjoint hfin
    (hO.inter hΨ'.isClosed.isOpen_compl) fun x hx =>
      ⟨hsub hx, fun h => disjoint_left.1 hZa h hx.1⟩
  have hZ' : ∀ τ, ∀ z ∈ φ '' Z, e τ z = z := fun τ z hz => hfix τ z fun h => h.2 hz
  obtain ⟨C, hC⟩ := hb'.exists_leavesRoom
  obtain ⟨τ, hgen, h1, h2⟩ := (hfreq.and_eventually
    ((hb'.toFollows.eventually (by simp) hΨ'.isWindow (hsm'.of_le (by norm_cast)) h0 hZ').and
      (hC.eventually hΨ'.isWindow hsm'.continuous h0 hZ'))).exists
  have hline : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, Fin m → ℝ).prod 𝓘(ℝ, ℂ)) ∞
      fun p : ℝ × A.diagram.Surface => (p.1 • τ, p.2) :=
    ((contDiff_id.smul contDiff_const).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨fun t => e (t • τ), ⟨hsm.comp hline, fun z => ?_, fun t z hz => hfix _ z fun h => hz h.1,
    fun _ _ h => h.elim⟩, fun t i => hea _ i, (key I _).2 ⟨?_, ⟨e τ '' C, ?_⟩⟩, fun c hc hcQ => ?_⟩
  · show e ((0 : ℝ) • τ) z = z
    rw [zero_smul, h0]
  all_goals simp only [one_smul]
  · have h : (⋃₀ range fun i => range (e τ ∘ b i)) = e τ '' ⋃₀ range fun i => range (b i) := by
      simp only [sUnion_range, image_iUnion, range_comp]
    rwa [h]
  · have h : (range fun i => range (e τ ∘ b i)) = image (e τ) '' range fun i => range (b i) := by
      rw [← range_comp]
      exact congrArg range (funext fun i => range_comp _ _)
    rwa [h]
  · exact hgen c hc hcQ

end Stage

section Relation

variable {n : FloerVertex X Flavour.hat s} {Z : Set n.diagram.Surface}
  {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ}

/-- **The moves on the surface carry the classes** when the circles follow the frame. -/
theorem isSurfaceRelation_leadsAlong (hg : 0 < n.diagram.genus) (hΨ : IsFrame Z Ψ)
    (hZ : n.diagram.basepoint ∈ Z) :
    IsSurfaceRelation n.diagram.lowerBody (following n.diagram Z Ψ 1) (following n.diagram Z Ψ I)
      (ReflTransGen (LeadsAlong (s := s) (f := Flavour.hat)
        fun j => n.diagram.inclusion '' square (Ψ j))) := by
  -- the frame on the surface of another vertex
  have key : ∀ {m : FloerVertex X Flavour.hat s},
      HasCirclesIn n.diagram.lowerBody (following n.diagram Z Ψ 1) (following n.diagram Z Ψ I)
        m.diagram →
      ∃ (Z' : Set m.diagram.Surface) (Ψ' : κ → OpenPartialHomeomorph m.diagram.Surface ℂ),
        IsFrame Z' Ψ' ∧ m.diagram.basepoint ∈ Z' ∧ (∀ j, m.diagram.inclusion '' square (Ψ' j) =
          n.diagram.inclusion '' square (Ψ j)) ∧
        ∀ {ζ : ℂ} {N : ℕ} {c : Fin N → Circle → m.diagram.Surface},
          (range fun i => range (m.diagram.inclusion ∘ c i)) ∈ following n.diagram Z Ψ ζ →
            Follows Z' Ψ' ζ (circleSet c) := by
    intro m hm
    have hgm : 0 < m.diagram.genus := genus_eq_of_lowerBody_eq hm.lowerBody_eq ▸ hg
    have hover := m.isOver_stage hgm
    obtain ⟨φ, hφ, he⟩ := exists_diffeomorph_stage (A := m.stage hgm) hg hover.isSide
      (hover.lowerBody_eq.symm.trans hm.lowerBody_eq)
    have hinj := m.diagram.isDiagram.complexStructure.isEmbedding.injective
    refine ⟨_, _, hΨ.map hφ, ⟨_, hZ, hinj ?_⟩, fun j => ?_, fun {ζ N c} hc => ?_⟩
    · exact (he _).trans (n.inclusion_basepoint.trans m.inclusion_basepoint.symm)
    · rw [square_carriedWindow, ← image_comp]
      exact image_congr fun x _ => he x
    · have h := ((mem_following_iff φ.toHomeomorph hinj he c).1 hc).toFollows
      rwa [sUnion_range] at h
  -- the third circles of a step
  have third : ∀ {m m' : FloerVertex X Flavour.hat s} {N N' : ℕ}
      {c : Fin N → Circle → m.diagram.Surface} {c' : Fin N' → Circle → m'.diagram.Surface}
      {e : m.diagram.Surface → m'.diagram.Surface},
      m'.diagram.inclusion ∘ e = m.diagram.inclusion →
      (range fun i => range (e ∘ c i)) = range (range ∘ c') →
        (range fun i => range (m'.diagram.inclusion ∘ c' i)) =
          range fun i => range (m.diagram.inclusion ∘ c i) := by
    intro m m' N N' c c' e he h
    have h' := congrArg (image (image m'.diagram.inclusion)) h
    rw [← range_comp, ← range_comp] at h'
    convert h'.symm using 3 with i i
    · exact range_comp _ _
    · rw [comp_apply, ← range_comp, ← Function.comp_assoc, he]
  refine ⟨fun h h' => h.trans h', fun h => .single (leadsAlong_of_isImage _ h),
    fun h => .single (leadsAlong_of_joined _ h).1, fun hg' hm h => .single ?_,
    fun hm hm' σ => .single ?_, fun hm hm' σ => .single ?_⟩
  all_goals obtain ⟨Z', Ψ', h1, h2, h3, h4⟩ := key hm
  all_goals simp only [← h3]
  · exact leadsAlong_of_diagram_eq hg' h h1 h2 (h4 hm.lower_mem) (h4 hm.upper_mem)
  · exact leadsAlong_upper σ h1 h2 (h4 hm.lower_mem) (h4 hm.upper_mem)
      (h4 (third σ.inclusion_eq.1 σ.upper_eq ▸ hm'.upper_mem))
  · exact leadsAlong_lower σ h1 h2 (h4 hm.lower_mem) (h4 hm.upper_mem)
      (h4 (third σ.inclusion_eq.1 σ.lower_eq ▸ hm'.lower_mem))

/-- **Diagrams that follow one frame.**  Moves join them, in both directions, whose maps carry the
classes on the generators with a point in each of the windows. -/
theorem reflTransGen_leadsAlong [Finite κ] {n' : FloerVertex X Flavour.hat s}
    (hg : 0 < n.diagram.genus) (hb : n'.diagram.lowerBody = n.diagram.lowerBody) (hΨ : IsFrame Z Ψ)
    (hZ : n.diagram.basepoint ∈ Z)
    (h₁ : FollowsFreely Z Ψ 1 (range fun i => range (n.diagram.lower i)))
    (h₂ : FollowsFreely Z Ψ I (range fun i => range (n.diagram.upper i)))
    (h₁' : FollowsFreely Z Ψ 1 (range fun i =>
      n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ n'.diagram.lower i)))
    (h₂' : FollowsFreely Z Ψ I (range fun i =>
      n.diagram.inclusion ⁻¹' range (n'.diagram.inclusion ∘ n'.diagram.upper i))) :
    ReflTransGen (LeadsAlong fun j => n.diagram.inclusion '' square (Ψ j)) n n' ∧
      ReflTransGen (LeadsAlong fun j => n.diagram.inclusion '' square (Ψ j)) n' n := by
  have hinj := n.diagram.isDiagram.complexStructure.isEmbedding.injective
  have hR := isSurfaceRelation_leadsAlong hg hΨ hZ
  have hmem : ∀ {ζ : ℂ} {N : ℕ} {c : Fin N → Circle → n.diagram.Surface},
      FollowsFreely Z Ψ ζ (range fun i => range (c i)) →
        (range fun i => range (n.diagram.inclusion ∘ c i)) ∈ following n.diagram Z Ψ ζ := by
    intro ζ N c h
    rw [following, mem_ofPred_eq, ← range_comp]
    convert h using 3 with i
    rw [comp_apply, range_comp, hinj.preimage_image]
  have hn : HasCirclesIn n.diagram.lowerBody (following n.diagram Z Ψ 1)
      (following n.diagram Z Ψ I) n.diagram := ⟨rfl, hmem h₁, hmem h₂⟩
  have hn' : HasCirclesIn n.diagram.lowerBody (following n.diagram Z Ψ 1)
      (following n.diagram Z Ψ I) n'.diagram := ⟨hb, by
        rw [following, mem_ofPred_eq, ← range_comp]
        exact h₁', by
        rw [following, mem_ofPred_eq, ← range_comp]
        exact h₂'⟩
  have hpq := fun (A : Stage X.toClosed) (hside : IsSide A.side)
      (hH : closure A.side = n.diagram.lowerBody)
      (hw : A.map '' range A.diagram.w = {X.basepoint}) =>
    And.intro (hasWoundSystems_following (s := s) (ζ' := I) hg hside hH hw hΨ hZ norm_one)
      (And.intro (hasWoundSystems_following (s := s) (ζ' := 1) hg hside hH hw hΨ hZ Complex.norm_I)
        (hasGeneralPosition_following hg hside hH hΨ))
  exact ⟨hR.of_hasCirclesIn hpq hg hn hn',
    hR.of_hasCirclesIn hpq (genus_eq_of_lowerBody_eq hb ▸ hg) hn' hn⟩

end Relation

end FurtherProofs.ContactClass

end
