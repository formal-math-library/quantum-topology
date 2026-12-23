/-
Two squares on the bottom edge of a solid cylinder are straightened.
-/
import Canon.Lemmas.BordismPresentation.Model.FaceMaps
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.CylinderCut
import Canon.Lemmas.NormalSurfaces.BallCells.DiscMaps

/-!
# Squares on the bottom edge of a cylinder

Two disjoint squares in the frontier of a solid cylinder, meeting the bottom just in their bottom
edges, are carried onto the straight squares over those edges by a homeomorphism of the cylinder
fixed on the bottom: the bottom with the squares is a disc, its complement in the frontier is a
disc with the same rim, and the map extends over that disc and then over the ball.

## Main results

* `FloerLinks.Greene.exists_cylinder_squares`: the straightening.
-/

open Set Metric Topology BorderedFloer.Gluing NormalSurfaces BallCut
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The solid cylinder. -/
private abbrev Cyl : Type := Canon.planeDisc × I

/-- The bottom of a cylinder and two squares. -/
private abbrev BottomSquares : Type := Canon.planeDisc ⊕ (Bool × unitSquare)

/-- The bottom and two squares as one map into the cylinder. -/
private def squaresMap (S : Bool → unitSquare → Canon.planeDisc × I) :
    BottomSquares → Canon.planeDisc × I :=
  Sum.elim (fun x => (x, 0)) fun p => S p.1 p.2

/-- The bottom edge of a square is glued to the rim of the bottom. -/
private def Glued (α : Bool → ℝ → closedBall (0 : E2) 1) (u v : BottomSquares) : Prop :=
  ∃ (b : Bool) (r : unitSquare), (r : ℝ × ℝ).2 = 0 ∧
    u = .inl (α b (r : ℝ × ℝ).1) ∧ v = .inr (b, r)

/-- The rim of the bottom with the two squares. -/
private def squaresRim (α : Bool → ℝ → closedBall (0 : E2) 1) : Set BottomSquares :=
  {u | match u with
    | .inl x => ‖(x : E2)‖ = 1 ∧ ∀ b, x ∉ α b '' Ioo 0 1
    | .inr (_, r) => (r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨ (r : ℝ × ℝ).2 = 1}

/-- The unit disc of the plane is a disc. -/
private theorem isBallPair_planeDisc :
    IsBallPair ℂ (univ : Set Canon.planeDisc) {x | ‖(x : E2)‖ = 1} := by
  let l := Complex.orthonormalBasisOneI.repr.symm
  refine ⟨(Homeomorph.Set.univ _).trans (l.toHomeomorph.subtype fun v => ?_),
    fun x => ?_⟩
  · simp
  · show ‖((x : Canon.planeDisc) : E2)‖ = 1 ↔ ‖l ((x : Canon.planeDisc) : E2)‖ = 1
    rw [l.norm_map]

/-- The unit square is a disc. -/
private theorem isBallPair_square :
    IsBallPair ℂ (univ : Set unitSquare) {r | (r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨
      (r : ℝ × ℝ).2 = 0 ∨ (r : ℝ × ℝ).2 = 1} := by
  obtain ⟨e, he⟩ := exists_homeomorph_rectangle_closedBall (zero_lt_one (α := ℝ))
    (zero_lt_one (α := ℝ))
  exact ⟨(Homeomorph.Set.univ _).trans e, fun x => he x.1⟩

/-- Disjoint squares in the frontier standing on their bottom edges. -/
private structure IsSquares (α : Bool → ℝ → closedBall (0 : E2) 1)
    (S : Bool → unitSquare → Canon.planeDisc × I) : Prop where
  continuous : ∀ b, Continuous (S b)
  injective : ∀ b b' r r', S b r = S b' r' → b = b' ∧ r = r'
  mem : ∀ b r, S b r ∈ cylinderBoundary
  height_eq_zero : ∀ (b : Bool) (r : unitSquare), ((S b r).2 : ℝ) = 0 ↔ (r : ℝ × ℝ).2 = 0
  bottom : ∀ (b : Bool) (r : unitSquare), (r : ℝ × ℝ).2 = 0 → S b r = (α b (r : ℝ × ℝ).1, 0)

section

variable {α : Bool → ℝ → closedBall (0 : E2) 1} {S : Bool → unitSquare → Canon.planeDisc × I}

/-- The bottom and the squares are glued along the bottom edges only. -/
private theorem IsSquares.map_eq_iff (h : IsSquares α S) (u v : BottomSquares) :
    squaresMap S u = squaresMap S v ↔ u = v ∨ Glued α u v ∨ Glued α v u := by
  constructor
  · intro e
    rcases u with x | ⟨b, r⟩ <;> rcases v with y | ⟨b', r'⟩ <;>
      simp only [squaresMap, Sum.elim_inl, Sum.elim_inr] at e
    · exact .inl (congrArg Sum.inl (congrArg Prod.fst e :))
    · have h0 : (r' : ℝ × ℝ).2 = 0 := (h.height_eq_zero b' r').1 (by rw [← e]; simp)
      rw [h.bottom b' r' h0] at e
      exact .inr (.inl ⟨b', r', h0, congrArg Sum.inl (congrArg Prod.fst e :), rfl⟩)
    · have h0 : (r : ℝ × ℝ).2 = 0 := (h.height_eq_zero b r).1 (by rw [e]; simp)
      rw [h.bottom b r h0] at e
      exact .inr (.inr ⟨b, r, h0, congrArg Sum.inl (congrArg Prod.fst e :).symm, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := h.injective b b' r r' e
      exact .inl rfl
  · rintro (rfl | ⟨b, r, h0, rfl, rfl⟩ | ⟨b, r, h0, rfl, rfl⟩)
    · rfl
    · exact (h.bottom b r h0).symm
    · exact h.bottom b r h0

/-- The bottom and the squares depend continuously on their point. -/
private theorem IsSquares.continuous_map (h : IsSquares α S) : Continuous (squaresMap S) :=
  (continuous_id.prodMk continuous_const).sumElim
    (continuous_prod_of_discrete_left.2 h.continuous)

/-- **The rest of the frontier is a disc** with the rim of the bottom and the squares as rim. -/
private theorem IsSquares.exists_cap (h : IsSquares α S) (hα : ∀ b, ContinuousOn (α b) (Icc 0 1))
    (hαs : ∀ b, ∀ u ∈ Icc (0 : ℝ) 1, ‖(α b u : E2)‖ = 1)
    (hαi : ∀ b b', ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, α b u = α b' v → b = b' ∧ u = v) :
    ∃ G R : Set (Canon.planeDisc × I), IsBallPair ℂ G R ∧ G ∩ range (squaresMap S) = G ∩ R ∧
      G ∩ R = squaresMap S '' squaresRim α ∧ range (squaresMap S) ∪ G = cylinderBoundary := by
  have : CompactSpace Canon.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have : CompactSpace (closedBall (0 : ℝ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let j₀ : Canon.planeDisc → Cyl := fun x => (x, 0)
  have hj₀ : IsEmbedding j₀ := ((continuous_id.prodMk continuous_const).isClosedEmbedding
    fun x y e => congrArg Prod.fst e).isEmbedding
  set D₀ : Set Cyl := range j₀ with hD₀
  set R₀ : Set Cyl := j₀ '' {x | ‖(x : E2)‖ = 1} with hR₀
  have hp₀ : IsBallPair ℂ D₀ R₀ := by
    simpa only [image_univ] using isBallPair_image_of_isEmbedding hj₀ isBallPair_planeDisc
  let sRim : Set unitSquare := {r | (r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨
      (r : ℝ × ℝ).2 = 0 ∨ (r : ℝ × ℝ).2 = 1}
  have hQ : ∀ b, IsBallPair ℂ (range (S b)) (S b '' sRim) := fun b => by
    simpa only [image_univ] using isBallPair_image_of_isEmbedding
      ((h.continuous b).isClosedEmbedding fun r r' e => (h.injective b b r r' e).2).isEmbedding
      isBallPair_square
  -- the edges as arcs
  have hI : ∀ t : closedBall (0 : ℝ) 1, ((t : ℝ) + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun t => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (by simpa using mem_closedBall_zero_iff.1 t.2)
    constructor <;> linarith
  let γ : Bool → closedBall (0 : ℝ) 1 → Cyl := fun b t => (α b (((t : ℝ) + 1) / 2), 0)
  have hγ : ∀ b, IsEmbedding (γ b) := fun b =>
    ((((hα b).comp_continuous (by fun_prop) hI).prodMk continuous_const).isClosedEmbedding
      fun s t e => Subtype.ext (by
        have := (hαi b b _ (hI s) _ (hI t) (congrArg Prod.fst e :)).2
        linarith)).isEmbedding
  let A : Bool → Set Cyl := fun b => range (γ b)
  let E : Bool → Set Cyl := fun b => γ b '' {t | ‖(t : ℝ)‖ = 1}
  have hA : ∀ b, IsBallPair ℝ (A b) (E b) := fun b => isBallPair_range_arc (hγ b)
  have hmemA : ∀ b p, p ∈ A b ↔ ∃ u ∈ Icc (0 : ℝ) 1, p = (α b u, 0) := fun b p => by
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, hI t, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⟨2 * u - 1, mem_closedBall_zero_iff.2 (abs_le.2
        ⟨by linarith [hu.1], by linarith [hu.2]⟩)⟩, ?_⟩
      show ((α b ((2 * u - 1 + 1) / 2) : closedBall (0 : E2) 1), (0 : I)) = _
      rw [show (2 * u - 1 + 1) / 2 = u by ring]
  have hmemO : ∀ b p, p ∈ A b \ E b ↔ ∃ u ∈ Ioo (0 : ℝ) 1, p = (α b u, 0) := fun b p => by
    constructor
    · rintro ⟨⟨t, rfl⟩, hne⟩
      have ht : ‖(t : ℝ)‖ < 1 :=
        (mem_closedBall_zero_iff.1 t.2).lt_of_ne fun e => hne ⟨t, e, rfl⟩
      rw [Real.norm_eq_abs, abs_lt] at ht
      exact ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(hmemA b _).2 ⟨u, Ioo_subset_Icc_self hu, rfl⟩, ?_⟩
      rintro ⟨t, ht, e⟩
      have he : ((t : ℝ) + 1) / 2 = u :=
        (hαi b b _ (hI t) u (Ioo_subset_Icc_self hu) (congrArg Prod.fst e :)).2
      have ht' : |(t : ℝ)| = 1 := ht
      rcases (abs_eq zero_le_one).1 ht' with e' | e' <;> rw [e'] at he <;>
        linarith [hu.1, hu.2]
  have hbot : ∀ b, ∀ u (hu : u ∈ Icc (0 : ℝ) 1),
      S b ⟨(u, 0), hu, by simp⟩ = (α b u, 0) := fun b u hu => h.bottom b _ rfl
  have hAR : ∀ b, A b ⊆ R₀ := fun b p hp => by
    obtain ⟨u, hu, rfl⟩ := (hmemA b p).1 hp
    exact ⟨_, hαs b u hu, rfl⟩
  have hAQ : ∀ b, A b ⊆ S b '' sRim := fun b p hp => by
    obtain ⟨u, hu, rfl⟩ := (hmemA b p).1 hp
    exact ⟨_, .inr (.inr (.inl rfl)), hbot b u hu⟩
  have hint : ∀ b, D₀ ∩ range (S b) = A b := fun b => by
    refine Subset.antisymm ?_ fun p hp => ⟨image_subset_range _ _ (hAR b hp),
      image_subset_range _ _ (hAQ b hp)⟩
    rintro _ ⟨⟨x, rfl⟩, r, hr⟩
    have h0 : (r : ℝ × ℝ).2 = 0 := (h.height_eq_zero b r).1 (by rw [hr]; simp [j₀])
    exact (hmemA b _).2 ⟨_, r.2.1, by rw [← hr, h.bottom b r h0]⟩
  have hQd : ∀ b b', b ≠ b' → Disjoint (range (S b)) (range (S b')) := fun b b' hb =>
    disjoint_left.2 fun _ ⟨r, hr⟩ ⟨r', hr'⟩ =>
      hb (h.injective b b' r r' (hr.trans hr'.symm)).1
  have hAd : Disjoint (A false) (A true) := (hQd false true (by simp)).mono
    (fun p hp => image_subset_range _ _ (hAQ false hp))
    (fun p hp => image_subset_range _ _ (hAQ true hp))
  -- the bottom with the squares is a disc
  have h₁ := isBallPair_union_of_arc hp₀ (hQ true) (hA true) (hint true) (hAR true) (hAQ true)
  set R₁ : Set Cyl := (D₀ ∩ R₀ ∪ range (S true) ∩ S true '' sRim) \ (A true \ E true)
  have hint₂ : (D₀ ∪ range (S true)) ∩ range (S false) = A false := by
    rw [union_inter_distrib_right, hint false,
      (hQd true false (by simp)).inter_eq, union_empty]
  have hAR₁ : A false ⊆ R₁ := fun p hp =>
    ⟨.inl ⟨image_subset_range _ _ (hAR false hp), hAR false hp⟩,
      fun hp' => disjoint_left.1 hAd hp hp'.1⟩
  have h₂ := isBallPair_union_of_arc h₁ (hQ false) (hA false) hint₂ hAR₁ (hAQ false)
  set R₂ : Set Cyl :=
    ((D₀ ∪ range (S true)) ∩ R₁ ∪ range (S false) ∩ S false '' sRim) \ (A false \ E false)
  have hrange : D₀ ∪ range (S true) ∪ range (S false) = range (squaresMap S) := by
    ext p
    constructor
    · rintro ((⟨x, rfl⟩ | ⟨r, rfl⟩) | ⟨r, rfl⟩)
      exacts [⟨.inl x, rfl⟩, ⟨.inr (true, r), rfl⟩, ⟨.inr (false, r), rfl⟩]
    · rintro ⟨x | ⟨_ | _, r⟩, rfl⟩
      exacts [.inl (.inl ⟨x, rfl⟩), .inr ⟨r, rfl⟩, .inl (.inr ⟨r, rfl⟩)]
  have hR₂sub : R₂ ⊆ range (squaresMap S) := fun p hp => hrange.subset
    (hp.1.imp (fun h' => h'.1) fun h' => h'.1)
  have hrim : R₂ = squaresMap S '' squaresRim α := by
    -- a point of a square is on an open edge only inside its bottom
    have hedge : ∀ b b' (r : unitSquare),
        ((r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨ (r : ℝ × ℝ).2 = 1) →
          S b r ∉ A b' \ E b' := fun b b' r hr hp => by
      obtain ⟨u, hu, e⟩ := (hmemO b' _).1 hp
      rw [← hbot b' u (Ioo_subset_Icc_self hu)] at e
      obtain ⟨-, rfl⟩ := h.injective _ _ _ _ e
      rcases hr with hr | hr | hr
      · exact hu.1.ne' hr
      · exact hu.2.ne hr
      · exact zero_ne_one hr
    have hcorner : ∀ b (r : unitSquare), r ∈ sRim → S b r ∉ A b \ E b →
        (r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨ (r : ℝ × ℝ).2 = 1 := fun b r hr hp => by
      rcases hr with hr | hr | hr | hr
      · exact .inl hr
      · exact .inr (.inl hr)
      · refine r.2.1.1.eq_or_lt.elim (fun e => .inl e.symm) fun hl =>
          r.2.1.2.eq_or_lt.elim (fun e => .inr (.inl e)) fun hu => absurd
            ((hmemO b _).2 ⟨_, ⟨hl, hu⟩, h.bottom b r hr⟩) hp
      · exact .inr (.inr hr)
    have hside : ∀ (r : unitSquare),
        ((r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨ (r : ℝ × ℝ).2 = 1) → r ∈ sRim := fun r hr =>
      hr.imp_right (Or.imp_right Or.inr)
    ext p
    constructor
    · rintro ⟨⟨-, (⟨-, x, hx, rfl⟩ | ⟨-, r, hr, rfl⟩), h1⟩ | ⟨-, r, hr, rfl⟩, h0⟩
      · refine ⟨.inl x, ⟨hx, ?_⟩, rfl⟩
        rintro (_ | _) ⟨u, hu, rfl⟩
        exacts [h0 ((hmemO false _).2 ⟨u, hu, rfl⟩), h1 ((hmemO true _).2 ⟨u, hu, rfl⟩)]
      · exact ⟨.inr (true, r), hcorner true r hr h1, rfl⟩
      · exact ⟨.inr (false, r), hcorner false r hr h0, rfl⟩
    · rintro ⟨x | ⟨b, r⟩, hu, rfl⟩
      · obtain ⟨hx, hne⟩ : ‖(x : E2)‖ = 1 ∧ ∀ b, x ∉ α b '' Ioo 0 1 := hu
        have hn : ∀ b, j₀ x ∉ A b \ E b := fun b hp => by
          obtain ⟨u, hu, e⟩ := (hmemO b _).1 hp
          exact hne b ⟨u, hu, (congrArg Prod.fst e :).symm⟩
        exact ⟨.inl ⟨.inl ⟨x, rfl⟩, .inl ⟨⟨x, rfl⟩, x, hx, rfl⟩, hn true⟩, hn false⟩
      · have hr : (r : ℝ × ℝ).1 = 0 ∨ (r : ℝ × ℝ).1 = 1 ∨ (r : ℝ × ℝ).2 = 1 := hu
        cases b
        · exact ⟨.inr ⟨⟨r, rfl⟩, r, hside r hr, rfl⟩, hedge false false r hr⟩
        · exact ⟨.inl ⟨.inr ⟨r, rfl⟩, .inr ⟨⟨r, rfl⟩, r, hside r hr, rfl⟩,
            hedge true true r hr⟩, hedge true false r hr⟩
  rw [hrange] at h₂
  obtain ⟨a, ha⟩ := h₂
  -- the complementary disc
  obtain ⟨Θ, hΘ⟩ := Canon.exists_homeomorph_cylinder_closedBall
  let φ : closedBall (0 : E3) 1 → Cyl := Θ.symm
  have hZ : φ '' {p | ‖(p : E3)‖ = 1} = cylinderBoundary := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (hΘ (Θ.symm p)).1 (by rw [Θ.apply_symm_apply]; exact hp)
    · exact fun hq => ⟨Θ q, (hΘ q).2 hq, Θ.symm_apply_apply q⟩
  let L := Complex.orthonormalBasisOneI.repr
  let κ : Canon.planeDisc ≃ₜ closedBall (0 : ℂ) 1 := L.symm.toHomeomorph.subtype fun v => by simp
  have hκ : ∀ x, ‖(κ x : ℂ)‖ = ‖(x : E2)‖ := fun x => L.symm.norm_map x
  let f : Canon.planeDisc → Cyl := fun x => a.symm (κ x)
  have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp (κ.trans a.symm).isEmbedding
  have hfr : range f = range (squaresMap S) := by
    show range (Subtype.val ∘ (κ.trans a.symm)) = _
    rw [(κ.trans a.symm).surjective.range_comp, Subtype.range_coe]
  have hfrim : f '' {p | ‖(p : E2)‖ = 1} = R₂ := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (ha (a.symm (κ x))).2 (by rw [a.apply_symm_apply, hκ]; exact hx)
    · intro hp
      refine ⟨κ.symm (a ⟨p, hR₂sub hp⟩), ?_, by simp [f]⟩
      show ‖(κ.symm (a ⟨p, hR₂sub hp⟩) : E2)‖ = 1
      rw [← hκ, κ.apply_symm_apply]
      exact (ha _).1 hp
  have hsubZ : range (squaresMap S) ⊆ cylinderBoundary := by
    rintro _ ⟨x | ⟨b, r⟩, rfl⟩
    exacts [.inr (.inl rfl), h.mem b r]
  obtain ⟨g, hg, hrims, hfg, hun⟩ := Canon.exists_disc_complement (φ := φ) Θ.symm.isEmbedding hf
    (hfr.subset.trans (hsubZ.trans hZ.symm.subset))
  rw [hfr] at hfg hun
  rw [hfrim] at hrims hfg
  have hG : IsBallPair ℂ (range g) R₂ := by
    rw [hrims, ← image_univ]
    exact isBallPair_image_of_isEmbedding hg isBallPair_planeDisc
  refine ⟨range g, R₂, hG, ?_, ?_, hun.trans hZ⟩
  · exact Subset.antisymm (fun p hp => ⟨hp.1, hfg ⟨hp.2, hp.1⟩⟩)
      fun p hp => ⟨hp.1, hR₂sub hp.2⟩
  · rw [inter_eq_right.2 (hrims.subset.trans (image_subset_range _ _)), hrim]

end

/-- **Two squares on the bottom edge of a cylinder are straightened** by a homeomorphism fixed on
the bottom. -/
theorem exists_cylinder_squares {α : Bool → ℝ → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hα : ∀ b, ContinuousOn (α b) (Icc 0 1))
    (hαs : ∀ b, ∀ u ∈ Icc (0 : ℝ) 1, ‖(α b u : EuclideanSpace ℝ (Fin 2))‖ = 1)
    (hαi : ∀ b b', ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, α b u = α b' v → b = b' ∧ u = v)
    {S : Bool → unitSquare → Canon.planeDisc × I} (hS : ∀ b, Continuous (S b))
    (hSi : ∀ b b' r r', S b r = S b' r' → b = b' ∧ r = r')
    (hSb : ∀ b r, S b r ∈ cylinderBoundary)
    (hS0 : ∀ (b : Bool) (r : unitSquare), ((S b r).2 : ℝ) = 0 ↔ (r : ℝ × ℝ).2 = 0)
    (hSα : ∀ (b : Bool) (r : unitSquare), (r : ℝ × ℝ).2 = 0 → S b r = (α b (r : ℝ × ℝ).1, 0)) :
    ∃ Ψ : Canon.planeDisc × I ≃ₜ Canon.planeDisc × I, (∀ x, Ψ (x, 0) = (x, 0)) ∧
      (∀ p, Ψ p ∈ cylinderBoundary ↔ p ∈ cylinderBoundary) ∧
      ∀ b (r : ↥unitSquare) (h : I), (h : ℝ) = (r : ℝ × ℝ).2 →
        Ψ (α b (r : ℝ × ℝ).1, h) = S b r := by
  classical
  have : CompactSpace Canon.planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace unitSquare := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let T : Bool → unitSquare → Canon.planeDisc × I := fun b r =>
    (α b (r : ℝ × ℝ).1, ⟨(r : ℝ × ℝ).2, r.2.2⟩)
  have hT : IsSquares α T :=
    { continuous := fun b => ((hα b).comp_continuous (by fun_prop) fun r => r.2.1).prodMk
        (Continuous.subtype_mk (by fun_prop) _)
      injective := fun b b' r r' e => by
        obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        obtain ⟨hb, hu⟩ := hαi b b' _ r.2.1 _ r'.2.1 e₁
        exact ⟨hb, Subtype.ext (Prod.ext hu (congrArg Subtype.val e₂ :))⟩
      mem := fun b r => .inl (hαs b _ r.2.1)
      height_eq_zero := fun b r => Iff.rfl
      bottom := fun b r hr => Prod.ext rfl (Subtype.ext hr) }
  have hS' : IsSquares α S := ⟨hS, hSi, hSb, hS0, hSα⟩
  obtain ⟨G, R, hG, hGA, hGR, hGun⟩ := hT.exists_cap hα hαs hαi
  obtain ⟨G', R', hG', hGA', hGR', hGun'⟩ := hS'.exists_cap hα hαs hαi
  -- the map of the bottom and the straight squares onto the given ones
  obtain ⟨e, he⟩ := BordismPresentation.Model.exists_homeomorph_range_of_eq_iff hT.continuous_map
    hS'.continuous_map fun u v => (hT.map_eq_iff u v).trans (hS'.map_eq_iff u v).symm
  let f : Canon.planeDisc × I → Canon.planeDisc × I :=
    fun p => if hp : p ∈ range (squaresMap T) then e ⟨p, hp⟩ else p
  have hf : ∀ u, f (squaresMap T u) = squaresMap S u := fun u =>
    (dif_pos (mem_range_self u)).trans (he u)
  have hfc : ContinuousOn f (range (squaresMap T)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun p => by
      simp only [Set.domRestrict_apply, Function.comp_apply, f, dif_pos p.2, Subtype.coe_eta]
  have hfb : BijOn f (range (squaresMap T)) (range (squaresMap S)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨u, (hf u).symm⟩
    · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ e'
      rw [hf, hf] at e'
      exact (hT.map_eq_iff u v).2 ((hS'.map_eq_iff u v).1 e')
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, mem_range_self u, hf u⟩
  have hfR : f '' (G ∩ R) = G' ∩ R' := by
    rw [hGR, hGR', image_image]
    exact image_congr fun u _ => hf u
  obtain ⟨F, hFc, hFb, hFA, -⟩ := exists_extend_cells (ι := Unit) (E := ℂ)
    (isCompact_range hT.continuous_map).isClosed (B := fun _ => G) (R := fun _ => R)
    (B' := fun _ => G') (R' := fun _ => R') (fun _ => hG) (fun _ => hG') (fun _ => hGA)
    (fun _ => hGA') (fun i j hij => absurd rfl hij) (fun i j hij => absurd rfl hij) hfc hfb
    fun _ => hfR
  simp only [iUnion_const, hGun, hGun'] at hFc hFb
  -- coning over the cylinder
  have hball : IsBallPair E3 (univ : Set (Canon.planeDisc × I)) cylinderBoundary := by
    obtain ⟨Θ, hΘ⟩ := Canon.exists_homeomorph_cylinder_closedBall
    exact ⟨(Homeomorph.Set.univ _).trans Θ, fun x => (hΘ x).symm⟩
  obtain ⟨k, hkc, hkb, hkF⟩ := exists_extend_ball hball hball (f := F)
    (by rwa [univ_inter]) (by rwa [univ_inter])
  rw [univ_inter] at hkF
  rw [continuousOn_univ] at hkc
  let Ψ : Canon.planeDisc × I ≃ₜ Canon.planeDisc × I :=
    hkc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k (bijOn_univ.1 hkb))
  have hon : ∀ u, Ψ (squaresMap T u) = squaresMap S u := fun u => by
    have hmem : squaresMap T u ∈ cylinderBoundary :=
      hGun.subset (.inl (mem_range_self u))
    exact (hkF hmem).trans ((hFA (mem_range_self u)).trans (hf u))
  refine ⟨Ψ, fun x => hon (.inl x), fun p => ⟨fun hp => ?_, fun hp => ?_⟩, fun b r s hs => ?_⟩
  · obtain ⟨q, hq, hqp⟩ := hFb.surjOn hp
    have hkq : k q = k p := (hkF hq).trans hqp
    rwa [← (bijOn_univ.1 hkb).1 hkq]
  · show k p ∈ cylinderBoundary
    rw [hkF hp]
    exact hFb.mapsTo hp
  · rw [show ((α b (r : ℝ × ℝ).1, s) : Canon.planeDisc × I) = squaresMap T (.inr (b, r)) from
      Prod.ext rfl (Subtype.ext hs)]
    exact hon (.inr (b, r))

end FloerLinks.Greene

end
