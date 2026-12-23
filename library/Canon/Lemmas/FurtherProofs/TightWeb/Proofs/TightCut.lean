/-
A tight link and a Hopf link, cut out of a closed manifold with instanton homology.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Proofs.HandleSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.DoubleExcision
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.OpenCollar
import Canon.Lemmas.FurtherProofs.SingularDetection.ClosureRank
import Canon.Lemmas.FurtherProofs.SingularDetection.TorusLines
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.HandleCut
import Canon.Lemmas.FurtherProofs.TightWeb.TurnedCollar
import Canon.Lemmas.FurtherProofs.TightWeb.TurnedHopf

/-!
# Tight links in closed manifolds with instanton homology

A tight link with an even number of circles, together with a Hopf link in a ball, is cut out of a
closed manifold the instanton homology of which is not zero.

## Main result

* `FurtherProofs.TightWeb.exists_isTorusCut`
-/

noncomputable section

open Set Function Topology Module
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open FarTopology.Excision (torusAngles)
open InstantonKnot (IsCircles IsLineOf IsOddSurface)
open InstantonKnot.Handle (outside)
open Orbifold (torusLine)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}

/-- **A tight link with a Hopf link in a ball** is cut out of a closed manifold with instanton
homology.  The dual line of its curve is the same over all tori, and round the Hopf link. -/
theorem exists_isTorusCut (F : InstantonKnot.Values) (B : InstantonKnot.Laws) [ConnectedSpace N]
    {T : Knot.Tube L} {oN : Manifold.Orientation (𝓡 3) N} (hT : T.PreservesOrientation oN)
    (hn : 0 < n) (he : Even n) (ht : IsTight L.carrier ∅) :
    ∃ (A : InstantonKnot.FloerSlice) (V : Fin n ⊕ Bool → Circle × ℂ → N) (j : N → A.Space)
      (U : Option (Fin n) → (Circle × Circle) × ℝ → A.Space)
      (m : Fin n ⊕ Bool → Option (Fin n) × Bool)
      (h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N)
      (P : A.Space → Matrix (Fin 2) (Fin 2) ℂ),
      IsTorusCut oN A.marked.orientation V j U m ∧ IsHopfCut L.carrier oN V m h ∧
      (∀ i, ∃ k, (m k).1 = i) ∧
      IsLineOf (𝓡 3) A.marked.curve P ∧ (∀ i z x, P (U i (z, x)) = torusLine z) ∧
      (∀ z x, hopfCollar (z, x) ∈ hopfCap →
        h (hopfCollar (z, x)) ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} →
        P (j (h (hopfCollar (z, x)))) = torusLine z) ∧
      (∀ i, U i ⁻¹' A.marked.curve = {1} ×ˢ univ) ∧
      ∀ p, p = 2 ∨ p = -2 → End.maxGenEigenspace A.orientation.muPoint p ≠ ⊥ := by
  obtain ⟨M, _, _, _, _, _, o, γ, Z, _, _, _, _, _, _, oZ, C, w, j, u, hj, -, hw, hC⟩ :=
    exists_isClosing hT hn he ht
  let i₀ : Fin n := ⟨0, hn⟩
  -- the first torus is odd
  let G := torusAngles.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  obtain ⟨g, -, -, hg⟩ := InstantonKnot.exists_forall_isCollar Z (Manifold.FlatTorus 2)
  obtain ⟨θ, hθ, hθv, -⟩ := hg (u := u i₀ ∘ G)
    (fun p => (G.isLocalDiffeomorph p).comp _ _ (hj.isLocalDiffeomorph i₀ _))
    ((hj.isOpenEmbedding i₀).injective.comp G.injective)
  have hodd : IsOddSurface w θ 1 := by
    obtain ⟨l, c, h1, h2, h3, h4⟩ := hw.1
    have h5 : torusAngles ⁻¹' {1} = {torusAngles.symm 1} := by
      ext s
      exact ⟨fun h => (torusAngles.symm_apply_apply s).symm.trans (congrArg _ h), fun h =>
        (congrArg _ h).trans (torusAngles.apply_symm_apply 1)⟩
    refine IsCircles.isOddSurface_of_isCollar ⟨h1, h2, h3, fun k t => (h4 k t).1⟩ hθ hθv
      (Surface.isOfType_torus.of_homeomorph torusAngles.toHomeomorph.symm)
      (finite_singleton (torusAngles.symm 1)) (by simp) one_pos fun t _ s => ?_
    rw [← h5]
    exact (Set.ext_iff.1 (hj.preimage_curve i₀) (torusAngles s, t)).trans
      (and_iff_left (mem_univ _))
  -- the slice
  obtain ⟨a, ⟨d⟩⟩ := B.exists_data (hodd.marked oZ)
  obtain ⟨ε, hε⟩ := B.exists_isParity d
  have := (hodd.marked oZ).finiteDimensional_homology d
  have h5 (p : ℂ) (hp : p = 2 ∨ p = -2) : End.maxGenEigenspace d.muPoint p ≠ ⊥ := by
    have h6 := SingularDetection.finrank_homology_eq B (A := hodd.marked oZ) hodd d (.inl rfl)
    have h7 := SingularDetection.finrank_homology_eq B (A := hodd.marked oZ) hodd d hp
    have h8 : 1 ≤ finrank ℂ ↥(End.maxGenEigenspace d.muPoint 2) :=
      Submodule.one_le_finrank_iff.2 fun h0 =>
        hC a d (le_bot_iff.1 (h0 ▸ d.suturedHomology_le C.fibreSurface))
    exact Submodule.one_le_finrank_iff.1 (by omega)
  -- the handle
  obtain ⟨e, he, h8⟩ := hj.exists_isTorusCut i₀
  obtain ⟨K, b, q, hq, hb, hb', hq', hK⟩ := InstantonKnot.exists_handle F B.toOperatorLaws
    (N := .ofData d hε (SurgeryFrame.nonempty_orientedFrame _)) e
    fun y hy => ⟨(he y hy).1, fun h => by
      obtain ⟨z, s, hs, rfl⟩ := (he y hy).2
      obtain ⟨s', hs'⟩ := (hθv.eq_one_iff _).1 h
      have h9 : (0 : ℝ) = s := congrArg Prod.snd ((hj.isOpenEmbedding i₀).injective hs')
      linarith⟩
  obtain ⟨V, j', U, m, h, hU, hh, hmi, hm, hUc, hjc⟩ := h8 hq hb hb' fun y hy => (hq' y hy).1
  -- the line
  obtain ⟨P₀, hP₀⟩ := InstantonKnot.Official.exists_isLineOf (hodd.marked oZ).orientation
    (hodd.marked oZ).isTransverseCurve
  obtain ⟨P₁, hP₁, h9⟩ := SingularDetection.exists_isLineOf_torusLine hP₀
    (fun i => (hj.isOpenEmbedding i).injective) hj.isLocalDiffeomorph
    (fun i k hik => (hj.disjoint_closure hik).mono subset_closure subset_closure)
    hj.preimage_curve 8
  obtain ⟨P, hP, h10⟩ := hq.exists_isLineOf (w' := K.marked.curve) (fun
    | true, x => (he _ (hb x).1).1
    | false, x => (he _ (hb' x).1).1) (fun y hy => (hq' y hy).2) hP₁
  have h11 (i) : ∃ t : Bool, ∀ z, ∀ y ∈ collarFibre (u i) b q z,
      P y = torusLine (if t then z.swap else z) := by
    rcases h9 i with h | h
    · refine ⟨false, ?_⟩
      rintro z _ ⟨_, ⟨⟨x, hx, rfl⟩, h12⟩, rfl⟩
      exact (h10 _ h12).trans (h z x hx.le)
    · refine ⟨true, ?_⟩
      rintro z _ ⟨_, ⟨⟨x, hx, rfl⟩, h12⟩, rfl⟩
      exact (h10 _ h12).trans (h z x hx.le)
  choose t ht using h11
  have h12 (i) (p) : U i p ∈ K.marked.curve ↔ p.1 = 1 := by
    obtain ⟨_, ⟨⟨x, -, rfl⟩, h12⟩, h13⟩ := hUc i p.1 p.2
    rw [show U i p = _ from h13.symm]
    exact (hq' _ fun h0 => let ⟨s, y, _, hy⟩ := mem_iUnion.1 h0; h12 s y hy).2.trans
      ((Set.ext_iff.1 (hj.preimage_curve _) (p.1, x)).trans (and_iff_left (mem_univ _)))
  obtain ⟨f, hf, hf', hf1, hf2⟩ := exists_squeeze
  let t' (i : Option (Fin n)) : Bool := t (i.getD i₀)
  obtain ⟨h', hh', h13⟩ := hh.exists_turn (m' := fun k => ((m k).1, (m k).2 ^^ t' (m k).1))
    (t := t i₀) fun s => by rw [← hm s]
  refine ⟨K, V, j', fun i => U i ∘ turnCollar f (t' i), _, h', P, hU.turn hf hf' hf2 t', hh', hmi,
    hP, fun i z x => ?_, fun z x hx hx' => ?_, fun i => Set.ext fun p => ?_, fun p hp =>
      hK p (h5 p hp)⟩
  · refine (ht _ _ _ (hUc i (turnCollar f (t' i) (z, x)).1 _)).trans (congrArg torusLine ?_)
    show (if t' i then _ else _) = z
    cases t' i <;> rfl
  · obtain ⟨y, hy, h14⟩ := h13 z x hx
    rw [h14] at hx' ⊢
    refine (ht _ _ _ (hjc _ y hy hx')).trans (congrArg torusLine ?_)
    cases t i₀ <;> rfl
  · refine (h12 i _).trans (Iff.trans ?_ (and_iff_left (mem_univ _)).symm)
    cases t' i
    · rfl
    · exact Prod.swap_eq_iff_eq_swap

end FurtherProofs.TightWeb

end
