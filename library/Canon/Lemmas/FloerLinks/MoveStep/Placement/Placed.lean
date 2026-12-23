/-
A move placed over a model.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.DiscFixed
import Canon.Lemmas.FloerLinks.MoveStep.Placement.CollarOrder
import Canon.Lemmas.FloerLinks.MoveStep.Placement.DrawsTransfer
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Models
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Redraw
import Canon.Lemmas.FloerLinks.MoveStep.Placement.TightPictures
import Canon.Lemmas.FoamCategories.Lasagna.Placement
import Canon.Lemmas.FoamCategories.Reidemeister.MovePieces

/-!
# Placed moves

If the ends of the arcs of the two sides of a move are in the order of those of a model, and maps
of the disc can match arcs and crossings of the sides with those of the model, then the sides can
be redrawn with a map of the move.

## Main definitions and results

* `FloerLinks.MovePlacement.HasRedrawnMap`: redrawings with a map of a move.
* `FloerLinks.MovePlacement.HasMatching`: maps of the disc match arcs and crossings.
* `FloerLinks.MovePlacement.KeepsOutside`: what a redrawing keeps outside.
* `FloerLinks.MovePlacement.hasMatching_of_carries`: carried arcs give matched crossings.
* `FloerLinks.MovePlacement.exists_redrawn_of_matching`: two redrawn tangles.
* `FloerLinks.MovePlacement.exists_moveMaps_of_matching`: the redrawn move.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.MovePlacement

variable {D D' S S' : DrawnDiagram} {c : ℝ × ℝ} {r R : ℝ} {a : ℕ} {L L' LS LS' : Fin a → ℕ}
  {g : Fin a → ℕ → Fin D.numEdges} {g' : Fin a → ℕ → Fin D'.numEdges}
  {gS : Fin a → ℕ → Fin S.numEdges} {gS' : Fin a → ℕ → Fin S'.numEdges}

/-- A map that takes the disc of radius `r` to that of radius `R` and the ends of the arcs of `S`
to those of `D` is completed inside the disc to one that carries arcs to arcs and crossings to
crossings, over branch first. -/
def HasMatching (hS : IsArcIndex S (roundDisc c r) LS gS)
    (h : IsArcIndex D (roundDisc c R) L g) : Prop :=
  ∀ T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), T '' roundDisc c r = roundDisc c R →
    (∃ R', ∀ x, R' ≤ ‖planeVector c x‖ → T x = x) →
    (∀ x, T (hS.rimPoint x) = h.rimPoint x) →
    ∃ (k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (σ : Fin a → ℝ → ℝ),
      (∀ x, R ≤ ‖planeVector c x‖ → k x = x) ∧
      (∀ i, ContinuousOn (σ i) (Icc 0 1) ∧ StrictMonoOn (σ i) (Icc 0 1) ∧ σ i 0 = 0 ∧ σ i 1 = 1 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, k (T ((hS.chain i).path t)) = (h.chain i).path (σ i t)) ∧
      ∀ q ∈ IsChainSystem.crossingTimes hS.chain,
        ((q.1.1, σ q.1.1 q.1.2), q.2.1, σ q.2.1 q.2.2) ∈ IsChainSystem.crossingTimes h.chain

/-- The diagrams have redrawings with a map of a move in a disc about `c` that is taken onto the
disc of radius `R`. -/
def HasRedrawnMap (N : ℕ) (D D' : DrawnDiagram) (c : ℝ × ℝ) (R : ℝ) : Prop :=
  ∃ (E E' : DrawnDiagram) (ρ : ℝ) (H H' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
    0 < ρ ∧ (CrossingsApart E ∧ CrossingsApart E') ∧
    (TouchesRimAtEnds E (roundDisc c ρ) ∧ TouchesRimAtEnds E' (roundDisc c ρ)) ∧
    (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D L χ → Draws E L (H.trans χ)) ∧
    (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D' L χ → Draws E' L (H'.trans χ)) ∧
    EqOn H H' (interior (roundDisc c ρ))ᶜ ∧ H '' roundDisc c ρ = roundDisc c R ∧
    ∃ f : GradedChainMap N E E' 0, IsReidemeisterMap (roundDisc c ρ) f

/-- The map fixes the crossings outside, which `E` has where `D` has them, and takes each segment
of `D` outside, which `E` has as well, into itself. -/
structure KeepsOutside (D E : DrawnDiagram) (c : ℝ × ℝ) (r R : ℝ) (m : ℕ)
    (H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  crossing : ∀ (x : Fin E.numCrossings) (y : Fin D.numCrossings), (x : ℕ) = y → (x : ℕ) < m →
    ∀ p, Placement.IsCrossPoint E x p → Placement.IsCrossPoint D y p ∧ H p = p
  segment : ∀ d, ¬InDisc D (roundDisc c R) d → ∃ e, ¬InDisc E (roundDisc c r) e ∧
    E.tail e = D.tail d ∧ E.head e = D.head d ∧
    MapsTo H (segment ℝ (D.tail d) (D.head d)) (segment ℝ (D.tail d) (D.head d))

/-- Carried arcs match when the over branches are told by one rule. -/
theorem hasMatching_of_carries {hS : IsArcIndex S (roundDisc c r) LS gS}
    {h : IsArcIndex D (roundDisc c R) L g} {m : ℕ} (hr : 0 < r) (hR : 0 < R)
    (hSf : FitsDisc S (roundDisc c r) 0) (hSt : TouchesRimAtEnds S (roundDisc c r))
    (hDf : FitsDisc D (roundDisc c R) m) (hDt : TouchesRimAtEnds D (roundDisc c R))
    {first : Bool} (hlay : ∀ q ∈ IsChainSystem.crossingTimes hS.chain, IsLayeredTimes first q)
    (hlay' : ∀ q ∈ IsChainSystem.crossingTimes h.chain, IsLayeredTimes first q)
    (hk : ∀ T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), T '' roundDisc c r = roundDisc c R →
      (∃ R', ∀ x, R' ≤ ‖planeVector c x‖ → T x = x) →
      (∀ i, T ((hS.chain i).path 0) = (h.chain i).path 0 ∧
        T ((hS.chain i).path 1) = (h.chain i).path 1) →
      ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, R ≤ ‖planeVector c x‖ → k x = x) ∧
        CarriesArcs (k ∘ T) (fun i => (hS.chain i).path) fun i => (h.chain i).path) :
    HasMatching hS h := by
  intro T hdisc hfixed hends
  obtain ⟨k, hfix, hcar⟩ := hk T hdisc hfixed fun i =>
    ⟨((congrArg T (hS.arcEnd_chain (i, false))).trans (hends (i, false))).trans
        (h.arcEnd_chain (i, false)).symm,
      ((congrArg T (hS.arcEnd_chain (i, true))).trans (hends (i, true))).trans
        (h.arcEnd_chain (i, true)).symm⟩
  choose σ hσc hσm hσ0 hσ1 hσk using hcar
  exact ⟨k, σ, hfix, fun i => ⟨hσc i, hσm i, hσ0 i, hσ1 i, fun t ht => hσk i t ht⟩,
    fun q hq => mem_crossingTimes_of_carries ((hS.isChainSystem hr hSf hSt).isArcs)
      ((h.isChainSystem hR hDf hDt).isArcs) (fun i => ⟨hσm i, hσ0 i, hσ1 i⟩) (k := k ∘ T)
      hσk hlay hlay' hq⟩

/-- A move map backwards whatever lies outside. -/
theorem HasLocalMaps.symm {N : ℕ} {U : Set (ℝ × ℝ)} (h : HasLocalMaps N S S' U) :
    HasLocalMaps N S' S U := fun E E' m hag hs hs' =>
  have ⟨_, hf⟩ := h E' E m hag.symm hs' hs
  have ⟨g, hg, _⟩ := hf.exists_inverse
  ⟨g, hg⟩

/-- A diagram with a tangle inside touches the rim as the tangle does. -/
theorem touchesRimAtEnds_of_sameInside {E : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ}
    (hS : TouchesRimAtEnds S U) (h : SameInside S E U m m') : TouchesRimAtEnds E U := by
  intro e he
  have key : ∀ {e}, InDisc E U e → ∃ f, InDisc S U f ∧ S.tail f = E.tail e ∧
      S.head f = E.head e := fun {e} he => by
    have : (E.tail e, E.head e) ∈ {x | ∃ e, InDisc E U e ∧ x = (E.tail e, E.head e)} :=
      ⟨e, he, rfl⟩
    rw [← h.1] at this
    obtain ⟨f, hf, ef⟩ := this
    exact ⟨f, hf, (Prod.mk.inj ef).1.symm, (Prod.mk.inj ef).2.symm⟩
  obtain ⟨f, hf, ht, hh⟩ := key he
  obtain ⟨h₁, h₂⟩ := hS f hf
  constructor
  · refine h₁.imp (fun h => ht ▸ h) fun ⟨e₀, hn, he₀⟩ => ?_
    obtain ⟨e', he'⟩ := (E.existsUnique_prev e).exists
    refine ⟨e', fun hin => ?_, he'⟩
    obtain ⟨f', hf', -, hh'⟩ := key hin
    exact hn (S.head_injective (he₀.trans ((hh'.trans (he'.trans ht.symm)).symm)) ▸ hf')
  · refine h₂.imp (fun h => hh ▸ h) fun ⟨e₀, hn, he₀⟩ => ?_
    obtain ⟨e', he'⟩ := (E.existsUnique_next e).exists
    refine ⟨e', fun hin => ?_, he'⟩
    obtain ⟨f', hf', ht', -⟩ := key hin
    exact hn (S.tail_injective (he₀.trans ((ht'.trans (he'.trans hh.symm)).symm)) ▸ hf')

/-- A map that fixes what is outside a disc keeps the disc. -/
theorem image_roundDisc_of_fix (hR : 0 < R) {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hk : ∀ x, R ≤ ‖planeVector c x‖ → k x = x) : k '' roundDisc c R = roundDisc c R := by
  ext y
  simp only [mem_image, mem_roundDisc_iff hR.le]
  constructor
  · rintro ⟨x, hx, rfl⟩
    by_contra hgt
    push Not at hgt
    rw [k.injective (hk _ hgt.le)] at hgt
    exact hgt.not_ge hx
  · intro hy
    refine ⟨k.symm y, ?_, k.apply_symm_apply y⟩
    by_contra hgt
    push Not at hgt
    have := hk _ hgt.le
    rw [k.apply_symm_apply] at this
    exact hgt.not_ge (this ▸ hy)

/-- **Placing a pair of tangles.**  Diagrams whose arcs in a disc, matched at the rim by a
permutation that keeps entries and exits, have ends in the order of those of a model are redrawn
with the model in a smaller disc, by maps that keep the outside and carry arcs to arcs. -/
theorem exists_redrawn_of_matching {m : ℕ} (ha : 0 < a) (hr : 0 < r) (hrR : r < R)
    (hag : AgreeOutside D D' (roundDisc c R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc c R))
    (h : IsArcIndex D (roundDisc c R) L g) (h' : IsArcIndex D' (roundDisc c R) L' g')
    (π : Equiv.Perm (Fin a × Bool)) (hπ : ∀ x, (π x).2 = x.2)
    (hrim : ∀ x, h'.rimPoint x = h.rimPoint (π x))
    (hagS : AgreeOutside S S' (roundDisc c r) 0) (haS : CrossingsApart S)
    (haS' : CrossingsApart S') (htS : TouchesRimAtEnds S (roundDisc c r))
    (htS' : TouchesRimAtEnds S' (roundDisc c r))
    (hS : IsArcIndex S (roundDisc c r) LS gS) (hS' : IsArcIndex S' (roundDisc c r) LS' gS')
    (hrimS : ∀ x, hS'.rimPoint x = hS.rimPoint (π x))
    (hord : HaveSameOrder c c R r h.rimPoint hS.rimPoint) (hM : HasMatching hS h)
    (hM' : HasMatching hS' h') :
    ∃ (E E' : DrawnDiagram) (H H' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      AgreeOutside E E' (roundDisc c r) m ∧
      (SameInside S E (roundDisc c r) 0 m ∧ SameInside S' E' (roundDisc c r) 0 m) ∧
      (CrossingsApart E ∧ CrossingsApart E') ∧
      (TouchesRimAtEnds E (roundDisc c r) ∧ TouchesRimAtEnds E' (roundDisc c r)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D L χ → Draws E L (H.trans χ)) ∧
      (∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D' L χ → Draws E' L (H'.trans χ)) ∧
      EqOn H H' (interior (roundDisc c r))ᶜ ∧ H '' roundDisc c r = roundDisc c R ∧
      (KeepsOutside D E c r R m H ∧ KeepsOutside D' E' c r R m H') ∧
      CarriesArcs H (fun i => (hS.chain i).path) (fun i => (h.chain i).path) ∧
      CarriesArcs H' (fun i => (hS'.chain i).path) (fun i => (h'.chain i).path) := by
  have hR := hr.trans hrR
  have hDf : FitsDisc D (roundDisc c R) m := hag.2.2.2.2.2.1
  have hD'f : FitsDisc D' (roundDisc c R) m := hag.2.2.2.2.2.2.1
  have hSf : FitsDisc S (roundDisc c r) 0 := hagS.2.2.2.2.2.1
  obtain ⟨n, f, θ, θ', hf, hθ, hθ', hfθ⟩ := hord
  obtain ⟨R₂, α, hcol⟩ := exists_isCollar hR hDf hclean h
  have hn : 1 < n := by
    have := Fintype.card_of_bijective hf
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
    omega
  obtain ⟨b, hbc, hb, hbα⟩ := hcol.exists_curves hR hn hf.1 (left_mem_Icc.2 hcol.lt.le) hθ
    fun i => (hcol.rimPoint_eq _).symm.trans (hfθ i).1
  obtain ⟨K, v, ρ, β, hc⟩ := exists_connectors c hr hrR (φ := fun i => b i R) (hb R) hθ'
  have hφ : ∀ i : Fin n, h.rimPoint (f i) = polarPoint c R (b i R) := fun i =>
    (hcol.rimPoint_eq _).trans (hbα i R (left_mem_Icc.2 hcol.lt.le)).symm
  obtain ⟨E, hEu, hE⟩ := exists_redrawing hr hrR hDf hclean h hSf hS hf hc hφ fun i => (hfθ i).2
  obtain ⟨E', hEE', hE'in⟩ := exists_insertion hagS hE.inside htS' hEu hE.fits
  have hE' : IsRedrawing E' D' S' c R r m K (fun i => (f i).2) v := hE.insertion hEE' hE'in hag
  obtain ⟨T, st, hstc, hstm, hst0, hstout, hTfix, hTdisc, hTconn, hTstub⟩ :=
    exists_collarTwist hr hrR hcol.lt hbc hb hbα hc
  have hT : ∀ x, r ≤ ‖planeVector c x‖ → R ≤ ‖planeVector c (T x)‖ := by
    intro x hx
    by_contra hlt
    have hmem : T x ∈ T '' interior (roundDisc c r) := by
      rw [T.image_interior, hTdisc, mem_interior_roundDisc_iff hR]
      exact not_le.1 hlt
    obtain ⟨y, hy, e⟩ := hmem
    exact hx.not_gt ((mem_interior_roundDisc_iff hr).1 (T.injective e ▸ hy))
  have hends : ∀ x, T (hS.rimPoint x) = h.rimPoint x := by
    intro x
    obtain ⟨i, rfl⟩ := hf.2 x
    have hK : v i K = hS.rimPoint (f i) := (hc.finish i).trans (hfθ i).2.symm
    rw [← hK, hTconn i (K - 1) (Nat.sub_lt hc.pos one_pos) _ (by
      rw [Nat.sub_add_cancel (show 1 ≤ K from hc.pos)]; exact left_mem_segment ℝ _ _),
      hc.norm_vertex i K le_rfl, hc.radius_last, hst0, hcol.rimPoint_eq]
  have hcol' : IsCollar D' c R R₂ h' fun x => α (π x) := hcol.agree hag h' π hπ hrim
  -- either side
  have side : ∀ {D₀ S₀ E₀ : DrawnDiagram} {L₀ LS₀ : Fin a → ℕ}
      {g₀ : Fin a → ℕ → Fin D₀.numEdges} {gS₀ : Fin a → ℕ → Fin S₀.numEdges}
      (h₀ : IsArcIndex D₀ (roundDisc c R) L₀ g₀)
      (hS₀ : IsArcIndex S₀ (roundDisc c r) LS₀ gS₀) (π₀ : Equiv.Perm (Fin a × Bool)),
      (∀ x, (π₀ x).2 = x.2) → FitsDisc D₀ (roundDisc c R) m →
      IsCollar D₀ c R R₂ h₀ (fun x => α (π₀ x)) →
      IsRedrawing E₀ D₀ S₀ c R r m K (fun i => (f i).2) v →
      (∀ x, T (hS₀.rimPoint x) = h₀.rimPoint x) → HasMatching hS₀ h₀ →
      ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, R ≤ ‖planeVector c x‖ → k x = x) ∧
        (KeepsOutside D₀ E₀ c r R m (T.trans k) ∧
          CarriesArcs (T.trans k) (fun i => (hS₀.chain i).path) fun i => (h₀.chain i).path) ∧
        ∀ {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (χ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)), Draws D₀ L χ → Draws E₀ L ((T.trans k).trans χ) := by
    intro D₀ S₀ E₀ L₀ LS₀ g₀ gS₀ h₀ hS₀ π₀ hπ₀ hfit hcol₀ hE₀ hends₀ hM₀
    have hf₀ : ∀ i, α (π₀ (π₀.symm (f i))) = α (f i) := fun i => by rw [π₀.apply_symm_apply]
    replace hE₀ : IsRedrawing E₀ D₀ S₀ c R r m K (fun i => (π₀.symm (f i)).2) v := by
      have e : ∀ i, (π₀.symm (f i)).2 = (f i).2 := fun i => by
        rw [← hπ₀, π₀.apply_symm_apply]
      simpa only [e] using hE₀
    obtain ⟨k, σ, hfix, hσ, hcross⟩ := hM₀ T hTdisc ⟨R₂, hTfix⟩ hends₀
    have hkT : ∀ x, r ≤ ‖planeVector c x‖ → (T.trans k) x = T x := fun x hx =>
      hfix _ (hT x hx)
    have hout : ∀ x, R₂ ≤ ‖planeVector c x‖ → (T.trans k) x = x := fun x hx => by
      rw [hkT x ((hrR.trans hcol.lt).le.trans hx), hTfix x hx]
    have hP : IsPlacement c r R R₂ (fun i => π₀.symm (f i)) K v (fun x => α (π₀ x))
        (T.trans k) st := by
      refine ⟨⟨hr, hrR, hcol.lt⟩, hstc, hstm, hst0, hstout, hout, π₀.symm.bijective.comp hf,
        fun i s hs x hx => ?_, fun i σ hσ => ?_⟩ <;> simp only [hf₀]
      · obtain ⟨σ, hσ, rfl⟩ := (hc.mem_segment_iff i i.isLt.le s hs x).1 hx
        have hge : r ≤ σ := (hc.radius_bounds hs).1.trans hσ.1
        rw [hkT _ (by rwa [norm_planeVector_polarPoint c (hr.le.trans hge)]), hTconn i s hs _ hx]
      · rw [hkT _ (by rw [norm_planeVector_polarPoint c (hR.le.trans hσ.1)]
                      exact hrR.le.trans hσ.1), hTstub i σ hσ]
    have hiso : ∃ ψ : PlaneIsotopy, ∀ x, ψ.toFun 1 x = (T.trans k) x := by
      refine MorseFlat.exists_planeIsotopy_of_fixed (r := R₂ + ‖planeVector 0 c‖) _ fun p hp =>
        hout p ?_
      rw [mem_roundDisc_iff (by linarith [hcol.lt, norm_nonneg (planeVector 0 c)]), not_le] at hp
      have e : planeVector 0 p = planeVector c p + planeVector 0 c := by
        apply Complex.ext <;> simp [planeVector]
      linarith [e ▸ norm_add_le (planeVector c p) (planeVector 0 c)]
    have hkeep : KeepsOutside D₀ E₀ c r R m (T.trans k) := by
      have hstub : ∀ d, ¬InDisc D₀ (roundDisc c R) d → ∀ X ∈ segment ℝ (D₀.tail d) (D₀.head d),
          ‖planeVector c X‖ ≤ R₂ → ∃ x, h₀.stub x = d ∧ ∃ σ ∈ Icc R R₂,
            X = polarPoint c σ (α (π₀ x) σ) := fun d hd X hX hle => by
        obtain ⟨x, rfl⟩ := hcol₀.outer d hd X hX hle
        rw [h₀.segment_stub] at hX
        exact ⟨x, rfl, (hcol₀.mem_iff x X).1 ⟨hX, hle⟩⟩
      refine ⟨fun x y e hlt p hp => ?_, fun d hd => ?_⟩
      · obtain ⟨a₁, a₂, a₃, a₄⟩ := hE₀.corner x y e hlt
        have hp' : Placement.IsCrossPoint D₀ y p := by
          simpa only [Placement.IsCrossPoint, a₁, a₂, a₃, a₄] using hp
        refine ⟨hp', hout p (le_of_not_ge fun hle => ?_)⟩
        obtain ⟨ho, hu⟩ := not_inDisc_of_outer (strictConvex_roundDisc c R).convex
          ⟨c, lt_mem_interior (by simp; positivity)⟩ hfit (c := y) (e ▸ hlt)
        obtain ⟨z, hz, σ, hσ, ez⟩ := hstub _ ho p hp'.1 hle
        obtain ⟨z', hz', σ', hσ', ez'⟩ := hstub _ hu p hp'.2 hle
        obtain rfl : σ = σ' := by
          have := congrArg (fun q => ‖planeVector c q‖) (ez.symm.trans ez')
          simpa only [norm_planeVector_polarPoint c (hR.le.trans hσ.1),
            norm_planeVector_polarPoint c (hR.le.trans hσ'.1)] using this
        exact hcol₀.ne z z' (fun q => Bool.noConfusion (branch_injective D₀ (b := true)
          (b' := false) (hz.symm.trans (q ▸ hz'))).2) _ hσ (ez.symm.trans ez')
      · have : (D₀.tail d, D₀.head d) ∈ {x | ∃ e, ¬InDisc E₀ (roundDisc c r) e ∧
            x = (E₀.tail e, E₀.head e)} := hE₀.outside ▸ .inl ⟨d, hd, rfl⟩
        obtain ⟨e, he, ee⟩ := this
        refine ⟨e, he, (Prod.mk.inj ee).1.symm, (Prod.mk.inj ee).2.symm, fun X hX => ?_⟩
        by_cases hle : ‖planeVector c X‖ ≤ R₂
        swap
        · rwa [hout X (not_le.1 hle).le]
        obtain ⟨x, rfl, σ, hσ, rfl⟩ := hstub d hd X hX hle
        obtain ⟨i, rfl⟩ := hP.bijective.2 x
        rw [hP.stub i σ hσ, h₀.segment_stub]
        refine ((hcol₀.mem_iff _ _).2 ⟨st σ, ⟨?_, ?_⟩, rfl⟩).1
        · exact hst0.symm.le.trans (hstm.monotone (hrR.le.trans hσ.1))
        · exact (hstm.monotone hσ.2).trans_eq (hstout R₂ le_rfl)
    have hcarry : CarriesArcs (T.trans k) (fun i => (hS₀.chain i).path)
        fun i => (h₀.chain i).path := fun i => ⟨σ i, hσ i⟩
    exact ⟨k, hfix, ⟨hkeep, hcarry⟩, fun L χ hdraw => draws_redrawing hfit hcol₀ hS₀ hc hE₀ hP hσ
      (fun x i kk s j l t hr₁ hr₂ ho hu he => by
        obtain ⟨y, i', k', s', j', l', t', h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
          hcross ((i, (hS₀.chain i).time kk s), j, (hS₀.chain j).time l t)
            ⟨x, i, kk, s, j, l, t, hr₁, hr₂, ho, hu, he, rfl⟩
        simp only [Prod.mk.injEq] at h₆
        obtain ⟨⟨rfl, e₁⟩, rfl, e₂⟩ := h₆
        exact ⟨y, k', s', l', t', h₁, h₂, h₃, h₄, h₅, e₁.symm, e₂.symm⟩)
      hiso hdraw⟩
  obtain ⟨k, hk, ⟨hkeep, hcar⟩, hdrawE⟩ := side h hS 1 (fun _ => rfl) hDf hcol hE hends hM
  obtain ⟨k', hk', ⟨hkeep', hcar'⟩, hdrawE'⟩ := side h' hS' π hπ hD'f hcol' hE' (fun x => by
    rw [hrimS, hrim]; exact hends (π x)) hM'
  refine ⟨E, E', T.trans k, T.trans k', hEE', ⟨hE.inside, hE'.inside⟩,
    ⟨hE.crossingsApart hr hrR hDf hap haS, hE'.crossingsApart hr hrR hD'f hap' haS'⟩,
    ⟨touchesRimAtEnds_of_sameInside htS hE.inside,
      touchesRimAtEnds_of_sameInside htS' hE'.inside⟩,
    hdrawE, hdrawE', fun x hx => ?_, ?_, ⟨hkeep, hkeep'⟩, hcar, hcar'⟩
  · have hge : r ≤ ‖planeVector c x‖ := not_lt.1 fun hlt =>
      hx ((mem_interior_roundDisc_iff hr).2 hlt)
    show k (T x) = k' (T x)
    rw [hk _ (hT x hge), hk' _ (hT x hge)]
  · show (k ∘ T) '' roundDisc c r = _
    rw [image_comp, hTdisc, image_roundDisc_of_fix hR hk]

/-- **Placing a move over a model.**  Redrawing gives a map of the move. -/
theorem exists_moveMaps_of_matching {N m : ℕ} (ha : 0 < a) (hr : 0 < r) (hrR : r < R)
    (hag : AgreeOutside D D' (roundDisc c R) m) (hap : CrossingsApart D)
    (hap' : CrossingsApart D') (hclean : IsCleanRim D (roundDisc c R))
    (h : IsArcIndex D (roundDisc c R) L g) (h' : IsArcIndex D' (roundDisc c R) L' g')
    (hrim : ∀ x, h.rimPoint x = h'.rimPoint x)
    (hagS : AgreeOutside S S' (roundDisc c r) 0) (haS : CrossingsApart S)
    (haS' : CrossingsApart S') (htS : TouchesRimAtEnds S (roundDisc c r))
    (htS' : TouchesRimAtEnds S' (roundDisc c r)) (hmaps : HasLocalMaps N S S' (roundDisc c r))
    (hS : IsArcIndex S (roundDisc c r) LS gS) (hS' : IsArcIndex S' (roundDisc c r) LS' gS')
    (hrimS : ∀ x, hS.rimPoint x = hS'.rimPoint x)
    (hord : HaveSameOrder c c R r h.rimPoint hS.rimPoint) (hM : HasMatching hS h)
    (hM' : HasMatching hS' h') :
    HasRedrawnMap N D D' c R := by
  obtain ⟨E, E', H, H', hEE', ⟨hin, hin'⟩, hapart, htouch, hdraw, hdraw', heq, himg, -⟩ :=
    exists_redrawn_of_matching ha hr hrR hag hap hap' hclean h h' 1 (fun _ => rfl)
      (fun x => (hrim x).symm) hagS haS haS' htS htS' hS hS' (fun x => (hrimS x).symm) hord hM hM'
  exact ⟨E, E', r, H, H', hr, hapart, htouch, hdraw, hdraw', heq, himg,
    hmaps E E' m hEE' hin hin'⟩

end FloerLinks.MovePlacement

end
