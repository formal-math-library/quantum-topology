/-
Ribbon diagrams over the square as ribbon graphs with free ends in a slab of space.
-/
import Canon.Bridge.Proofs.CGP.Exists.PiecesLoose
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SlabGraph

/-!
# Ribbon diagrams over the square as ribbon graphs with free ends

Every ribbon diagram over the square (`RibbonGraphB.Diagram`) is a ribbon graph of space with free
ends (`Canon.Skein.RibbonTangle.Tangle`) between two heights, and a ribbon graph of space is a
ribbon diagram exactly when it runs through the slab between them.

## Main results

* `Published2.Links.RibbonGraph.exists_slabMatch`: every ribbon diagram is a ribbon graph of space.
* `Published2.Links.RibbonGraph.exists_diagram_iff`: the ribbon graphs of space that are ribbon
  diagrams from `A` to `B`.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour)
open Canon.Skein.RibbonTangle (Tangle Space speed framing IsFreeEnd)
open RibbonGraphB (det3 level unitSquare openCube dirParam IsSameCoupon shear portAt)
open RibbonGraphB.Diagram.Realisation (loopIndex edgeIndex portEquiv)
open RibbonSkein.OtherBridge (slabChart slabLinear slabInv labelArrow)

variable {a b : ℝ}

/-- The differential of the map of the cube onto the slab. -/
theorem mfderiv_slabChart (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (slabChart a b) p v : Space) = slabLinear a b v :=
  (DFunLike.congr_fun mfderiv_eq_fderiv v).trans (RibbonSkein.OtherBridge.fderiv_slabChart p v)

/-- The map of the cube onto the slab embeds space. -/
theorem isEmbeddingOn_slabChart (h : a < b) :
    RibbonGraphB.IsEmbeddingOn (𝓡 3) (slabChart a b) univ where
  isOpen := isOpen_univ
  smooth := RibbonSkein.OtherBridge.contDiff_slabChart.contMDiff.contMDiffOn
  injOn := (RibbonSkein.OtherBridge.slabChart_injective h).injOn
  immersed p _ := by
    rw [mfderiv_eq_fderiv, (RibbonSkein.OtherBridge.hasFDerivAt_slabChart p).fderiv]
    exact Function.LeftInverse.injective (slabVector_slabLinear h.ne)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : RibbonGraphB.Boundary V} {D : RibbonGraphB.Diagram A B}

/-- The pieces of a ribbon diagram in normal form, moved to the slab. -/
def slabPieces (a b : ℝ) (R : D.Realisation) :
    Canon.RibbonPieces V (CouponColour V) (𝓡 3) Space where
  numLoops := Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = true}
  numEdges := Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false}
  numCoupons := D.graph.coupons
  loop i := R.band (𝓡 3) (slabChart a b) (loopIndex D i).1
  edge i := R.band (𝓡 3) (slabChart a b) (edgeIndex D i).1
  coupon c q := slabChart a b (D.plaque c (shear (R.g c) q))
  loopColour i := D.colouring.ribbon (loopIndex D i).1
  edgeColour i := D.colouring.ribbon (edgeIndex D i).1
  label := ((labellingEquivColouring V D.graph).symm D.colouring).lab

/-- The annuli of a ribbon diagram as framed circles in the slab. -/
theorem isFramedLinkBand_slabPieces (h : a < b) (R : D.Realisation) :
    Canon.IsFramedLinkBand (slabPieces a b R).loop where
  smooth i := contMDiffOn_univ.1 (R.contMDiffOn_band (isEmbeddingOn_slabChart h) _ fun _ _ =>
    mem_univ _)
  periodic i t := by
    have hr := (loopIndex D i).2
    exact congrArg (tangentMap 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (slabChart a b))
      (Bundle.TotalSpace.ext (RibbonGraphB.periodic_comp_dirParam (D.annular_periodic _ hr).1 _ t)
        (heq_of_eq (RibbonGraphB.periodic_comp_dirParam (R.side_periodic _ hr) _ t)))
  injective i j s t he := by
    have h' := RibbonSkein.OtherBridge.slabChart_injective h he
    rw [← D.strand_fract (loopIndex D i).2, ← D.strand_fract (loopIndex D j).2] at h'
    obtain ⟨hr, hs⟩ := D.strand_injective _ _ _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ h'
    obtain rfl : i = j := (loopIndex D).injective (Subtype.ext hr)
    refine ⟨rfl, ?_⟩
    have he : Int.fract (dirParam (D.graph.dir (loopIndex D i).1) s) =
        Int.fract (dirParam (D.graph.dir (loopIndex D i).1) t) := by
      refine hs.resolve_right fun h1 => (abs_sub_lt_iff.2 ⟨?_, ?_⟩).ne h1.2 <;>
        linarith [Int.fract_nonneg (dirParam (D.graph.dir (loopIndex D i).1) s),
          Int.fract_lt_one (dirParam (D.graph.dir (loopIndex D i).1) s),
          Int.fract_nonneg (dirParam (D.graph.dir (loopIndex D i).1) t),
          Int.fract_lt_one (dirParam (D.graph.dir (loopIndex D i).1) t)]
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 he
    cases hd : D.graph.dir (loopIndex D i).1 <;> rw [hd] at hk
    · simp only [dirParam, Bool.false_eq_true, if_false] at hk
      exact ⟨k, by linarith⟩
    · simp only [dirParam, if_true] at hk
      exact ⟨-k, by push_cast; linarith⟩
  independent i t := by
    have hr := (loopIndex D i).2
    set r := (loopIndex D i).1
    have e := R.velocity_band (isEmbeddingOn_slabChart h) r (t := t) (mem_univ _)
      (uniqueMDiffWithinAt_univ 𝓘(ℝ))
    rw [mfderivWithin_univ] at e
    have h1 := (D.annular_periodic r hr).1
    have h3 := R.side_periodic r hr
    set u := dirParam (D.graph.dir r) t with hu
    have hf : ∀ {β : Type} (f : ℝ → β), Function.Periodic f 1 → f (Int.fract u) = f u :=
      fun f hf => (RibbonSkein.OtherBridge.periodic_eq_fract hf u).symm
    have h := R.independent_band (isEmbeddingOn_slabChart h) r
      ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩ (mem_univ _)
    have hd : D.dirVel r (Int.fract u) = D.dirVel r u := by
      rw [RibbonGraphB.Diagram.dirVel, RibbonGraphB.Diagram.dirVel,
        hf _ fun x => RibbonGraphB.deriv_add_one_of_periodic h1 x]
    rw [hd, hf _ h1, hf _ h3] at h
    rw [← e] at h
    exact h

/-- The labels of the coupons of a ribbon diagram. -/
abbrev diagramLabelling (D : RibbonGraphB.Diagram A B) : D.graph.Labelling V (CouponColour V) :=
  (labellingEquivColouring V D.graph).symm D.colouring

/-- The point of the slab at a place of a coupon. -/
theorem portAt_slabPieces (R : D.Realisation) (x : Σ c, ((diagramLabelling D).lab c).Port) :
    (slabPieces a b R).portAt x = slabChart a b (D.strand
      (D.graph.legEnd (portEquiv (diagramLabelling D) x)).1
      (level (D.graph.legEnd (portEquiv (diagramLabelling D) x)).2)) := by
  obtain ⟨c, p⟩ := x
  have hc : (portEquiv (diagramLabelling D) ⟨c, p⟩).coupon = c := by rcases p with p | p <;> rfl
  rw [D.strand_legEnd, ← R.isSquareShear.shear_port, hc,
    ← RibbonGraphB.Diagram.Realisation.portPoint_eq]
  rfl

/-- The point of the slab at an end of an arc. -/
theorem endPoint_slabPieces (R : D.Realisation) (i : Fin (slabPieces a b R).numEdges) (k : Fin 2) :
    (slabPieces a b R).endPoint (i, k) = slabChart a b (D.strand (edgeIndex D i).1
      (level (finTwoEquiv k == D.graph.dir (edgeIndex D i).1))) := by
  rw [← RibbonGraphB.dirParam_end]
  rfl

/-- An end of an arc at a place of a coupon is the end of the leg there. -/
theorem legEnd_of_endPoint_eq (h : a < b) (R : D.Realisation)
    {i : Fin (slabPieces a b R).numEdges} {k : Fin 2}
    {x : Σ c, ((diagramLabelling D).lab c).Port}
    (he : (slabPieces a b R).endPoint (i, k) = (slabPieces a b R).portAt x) :
    D.graph.legEnd (portEquiv (diagramLabelling D) x) =
      ((edgeIndex D i).1, finTwoEquiv k == D.graph.dir (edgeIndex D i).1) := by
  rw [endPoint_slabPieces, portAt_slabPieces] at he
  obtain ⟨hr, hs⟩ := D.strand_injective _ _ _ _ (RibbonGraphB.level_mem_Icc _)
    (RibbonGraphB.level_mem_Icc _) (RibbonSkein.OtherBridge.slabChart_injective h he)
  have hs' := hs.resolve_right fun h1 => by simp [(edgeIndex D i).2] at h1
  refine Prod.ext hr.symm ?_
  revert hs'
  cases (D.graph.legEnd (portEquiv (diagramLabelling D) x)).2 <;>
    cases finTwoEquiv k == D.graph.dir (edgeIndex D i).1 <;> simp [level]

/-- Every leg is the end of an arc at its place. -/
theorem exists_endPoint_eq (R : D.Realisation) (ℓ : D.graph.Leg) :
    ∃ i k, (slabPieces a b R).endPoint (i, k) =
      (slabPieces a b R).portAt ((portEquiv (diagramLabelling D)).symm ℓ) := by
  refine ⟨(edgeIndex D).symm ⟨(D.graph.legEnd ℓ).1, D.graph.annular_legEnd ℓ⟩,
    finTwoEquiv.symm ((D.graph.legEnd ℓ).2 == D.graph.dir (D.graph.legEnd ℓ).1),
    (endPoint_slabPieces R _ _).trans ?_⟩
  rw [portAt_slabPieces, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine congrArg (fun e => slabChart a b (D.strand (D.graph.legEnd ℓ).1 (level e))) ?_
  dsimp only
  cases (D.graph.legEnd ℓ).2 <;> cases D.graph.dir (D.graph.legEnd ℓ).1 <;> rfl

/-- The reparametrised squares stay in the unit square. -/
theorem shear_mem_unitSquare (R : D.Realisation) (c : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : shear (R.g c) q ∈ unitSquare :=
  (RibbonGraphB.bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
    (R.isSquareShear.pos c)).mapsTo hq

/-- At a place of a coupon the ribbon has the colour and the direction of the place, runs along the
vertical lines of the square and is framed along its base. -/
theorem attached_slabPieces (R : D.Realisation)
    {i : Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false})} {k : Fin 2}
    (c : Fin D.graph.coupons) (p : ((diagramLabelling D).lab c).Port)
    (hl : D.graph.legEnd (portEquiv (diagramLabelling D) ⟨c, p⟩) =
      ((edgeIndex D i).1, finTwoEquiv k == D.graph.dir (edgeIndex D i).1)) :
    D.colouring.ribbon (edgeIndex D i).1 = (((diagramLabelling D).lab c).portEnd p).1 ∧
      decide (k = 1) = ((diagramLabelling D).lab c).arrives p ∧
      ∃ x y : ℝ, 0 < (if (((diagramLabelling D).lab c).portEnd p).2 then x else -x) ∧ x * y < 0 ∧
        D.dirVel (edgeIndex D i).1 (dirParam (D.graph.dir (edgeIndex D i).1) ((k : ℕ) : ℝ)) =
          x • fderiv ℝ (fun q => D.plaque c (shear (R.g c) q))
            (((diagramLabelling D).lab c).portPoint p) (0, 1) ∧
        R.side (edgeIndex D i).1 (dirParam (D.graph.dir (edgeIndex D i).1) ((k : ℕ) : ℝ)) =
          y • fderiv ℝ (fun q => D.plaque c (shear (R.g c) q))
            (((diagramLabelling D).lab c).portPoint p) (1, 0) := by
  have hp := RibbonGraphB.Diagram.Realisation.portPoint_eq (diagramLabelling D) c p
  have hend := RibbonGraphB.Diagram.Realisation.portEnd_eq (diagramLabelling D) c p
  have harr := RibbonGraphB.Diagram.Realisation.arrives_eq (diagramLabelling D) c p
  set ℓ := portEquiv (diagramLabelling D) ⟨c, p⟩
  have hc : ℓ.coupon = c := by rcases p with p | p <;> rfl
  obtain ⟨β, hβ, hv⟩ := R.isSquareShear.dirVel_leg ℓ
  obtain ⟨γ, hγ, hs⟩ := R.side_leg ℓ
  rw [hl, ← RibbonGraphB.dirParam_end] at hv hs
  refine ⟨?_, ?_, RibbonGraphB.legSign D.graph ℓ * β, γ * -RibbonGraphB.legSign D.graph ℓ, ?_, ?_,
    ?_, ?_⟩
  · rw [hend, hl]
    rfl
  · rw [harr, hl]
    fin_cases k <;> cases D.graph.dir (edgeIndex D i).1 <;> simp [finTwoEquiv]
  · rw [hend, RibbonGraphB.legSign]
    cases D.graph.upward (D.graph.legEnd ℓ) !ℓ.top <;> simp [RibbonGraphB.outward, hβ]
  · nlinarith [mul_pos hβ hγ, RibbonGraphB.legSign_mul_self D.graph ℓ]
  · rw [hv, hp, hc]
  · rw [hs, RibbonGraphB.Diagram.baseSide, smul_smul, hp, hc]

/-- **The pieces of a ribbon diagram fit together** as those of a ribbon graph. -/
theorem isValid_slabPieces (h : a < b) (R : D.Realisation) : (slabPieces a b R).IsValid := by
  have hψ := isEmbeddingOn_slabChart h
  have hinj := RibbonSkein.OtherBridge.slabChart_injective h
  have hsq : Icc (0 : ℝ × ℝ) 1 = unitSquare := RibbonSkein.OtherBridge.unitSquare_eq.symm
  have hK : ∀ c, ContDiff ℝ ∞ fun q => D.plaque c (shear (R.g c) q) := fun c =>
    (D.plaque_contDiff c).comp (RibbonGraphB.contDiff_shear (R.isSquareShear.contDiff c))
  have hdiff : ∀ c q v, (Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ((slabPieces a b R).coupon c) q v :
      Space) = slabLinear a b (fderiv ℝ (fun q => D.plaque c (shear (R.g c) q)) q v) := by
    intro c q v
    have h1 := (RibbonSkein.OtherBridge.hasFDerivAt_slabChart (a := a) (b := b) _).comp q
      ((hK c).differentiable (by simp) q).hasFDerivAt
    refine (DFunLike.congr_fun mfderiv_eq_fderiv v).trans ?_
    exact DFunLike.congr_fun h1.fderiv v
  refine ⟨isFramedLinkBand_slabPieces h R, fun i => R.contMDiffOn_band hψ _ fun _ _ => mem_univ _,
    fun i t ht => ?_, fun c => ?_, fun c q hq => ?_, fun x hx y hy he => ?_, fun x hx y hy he => ?_,
    fun i j s t ht he => ?_, fun i s c => ?_, fun i t ht c => ?_, fun x hx c => ?_, fun x => ?_,
    fun i k c p he => ?_⟩
  · have h1 := R.independent_band hψ (edgeIndex D i).1
      (s := dirParam (D.graph.dir (edgeIndex D i).1) t) (RibbonGraphB.dirParam_mem_Icc ht)
      (mem_univ _)
    rw [← R.velocity_band hψ (edgeIndex D i).1 (mem_univ _)
      ((uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt)] at h1
    exact h1
  · exact (RibbonSkein.OtherBridge.contDiff_slabChart.comp (hK c)).contMDiff
  · intro v w hvw
    have h1 := (hdiff c q v).symm.trans (hvw.trans (hdiff c q w))
    exact R.isSquareShear.plaque_immersion c (hsq ▸ hq)
      (Function.LeftInverse.injective (slabVector_slabLinear h.ne) h1)
  · obtain ⟨hr, hs⟩ := D.strand_injective _ _ _ _ (RibbonGraphB.dirParam_mem_Icc hx)
      (RibbonGraphB.dirParam_mem_Icc hy) (hinj he)
    have hxy : x.1 = y.1 := (edgeIndex D).injective (Subtype.ext hr)
    have hs' := hs.resolve_right fun h1 => by simp [(edgeIndex D x.1).2] at h1
    rw [← hxy] at hs'
    exact Prod.ext hxy (RibbonGraphB.dirParam_injective _ hs')
  · have h1 := R.isSquareShear.plaque_injective (hsq ▸ hx) (hsq ▸ hy) (hinj he)
    exact Prod.ext h1.1 h1.2
  · have h' := hinj he
    rw [← D.strand_fract (loopIndex D i).2] at h'
    obtain ⟨hr, -⟩ := D.strand_injective _ _ _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      (RibbonGraphB.dirParam_mem_Icc ht) h'
    exact Bool.noConfusion ((loopIndex D i).2.symm.trans (hr ▸ (edgeIndex D j).2))
  · rintro ⟨q, hq, he⟩
    have h' := hinj he.symm
    rw [← D.strand_fract (loopIndex D i).2] at h'
    obtain ⟨e, top, hl, -⟩ := D.strand_plaque _ c _ _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      (shear_mem_unitSquare R c (hsq ▸ hq)) h'
    exact D.graph.annular_not_leg _ _ _ _ (loopIndex D i).2 hl
  · rintro ⟨q, hq, he⟩
    obtain ⟨e, top, -, hs, -⟩ := D.strand_plaque _ c _ _
      (RibbonGraphB.dirParam_mem_Icc (Ioo_subset_Icc_self ht))
      (shear_mem_unitSquare R c (hsq ▸ hq)) (hinj he.symm)
    have h1 := RibbonGraphB.dirParam_mem_Ioo (d := D.graph.dir (edgeIndex D i).1) ht
    rw [hs] at h1
    cases e <;> simp [level] at h1
  · rintro ⟨q, hq, he⟩
    obtain ⟨i, k⟩ := x
    rw [endPoint_slabPieces] at he
    obtain ⟨e, top, hl, hs, -⟩ := D.strand_plaque _ c _ _ (RibbonGraphB.level_mem_Icc _)
      (shear_mem_unitSquare R c (hsq ▸ hq)) (hinj he.symm)
    obtain ⟨idx, hidx⟩ := D.graph.exists_legEnd_eq hl
    refine hx ⟨(portEquiv (diagramLabelling D)).symm ⟨c, top, idx⟩, ?_⟩
    rw [endPoint_slabPieces, portAt_slabPieces, Equiv.apply_symm_apply, hidx, hs]
  · obtain ⟨i, k, he⟩ := exists_endPoint_eq (a := a) (b := b) R (portEquiv (diagramLabelling D) x)
    exact ⟨_, he.trans (congrArg (slabPieces a b R).portAt
      ((portEquiv (diagramLabelling D)).symm_apply_apply x))⟩
  · obtain ⟨h1, h2, x, y, hx, hxy, hv, hs⟩ :=
      attached_slabPieces R c p (legEnd_of_endPoint_eq h R he)
    have hvel := R.velocity_band hψ (edgeIndex D i).1 (mem_univ _)
      ((uniqueDiffOn_Icc zero_lt_one _ (Canon.arcEnd_mem_Icc k)).uniqueMDiffWithinAt)
    refine ⟨h1, h2, x, y, hx, hxy, ?_, ?_⟩
    · refine hvel.trans ((mfderiv_slabChart _ _).trans ?_)
      rw [hv, map_smul]
      exact congrArg (x • ·) (hdiff c _ _).symm
    · refine (mfderiv_slabChart _ _).trans ?_
      dsimp only
      rw [hs, map_smul]
      exact congrArg (y • ·) (hdiff c _ _).symm

/-- The ribbon of a piece: the first pieces are the annuli, the others the remaining ribbons. -/
def pieceRibbon (D : RibbonGraphB.Diagram A B) :
    Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = true}) ⊕
      Fin (Fintype.card {r : Fin D.graph.ribbons // D.graph.annular r = false}) ≃
        Fin D.graph.ribbons :=
  ((loopIndex D).sumCongr ((edgeIndex D).trans (Equiv.subtypeEquivRight fun r => by simp))).trans
    (Equiv.sumCompl fun r => D.graph.annular r = true)

/-- **The pieces of a ribbon diagram make a ribbon graph that is the diagram.** -/
def slabMatch (h : a < b) (R : D.Realisation) :
    SlabMatch a b (isValid_slabPieces h R).toGraph D where
  ribbon := pieceRibbon D
  coupon := Equiv.refl _
  annular_eq e := by
    rcases e with i | i
    · exact (loopIndex D i).2
    · exact (edgeIndex D i).2
  colour_eq e := by rcases e with i | i <;> rfl
  strand_eq e t _ := by
    rcases e with i | i <;> exact (RibbonSkein.OtherBridge.slabInv_slabChart h.ne _).symm
  framing_pos e t ht := by
    have key : ∀ r : Fin D.graph.ribbons, ∀ J : Set ℝ, UniqueMDiffWithinAt 𝓘(ℝ) J t →
        (D.graph.annular r = true ∨ t ∈ Icc (0 : ℝ) 1) →
        0 < det3 (slabVector a b (mfderivWithin 𝓘(ℝ) (𝓡 3)
            (fun u => (R.band (𝓡 3) (slabChart a b) r u).proj) J t (1 : ℝ) : Space))
          (slabVector a b ((R.band (𝓡 3) (slabChart a b) r t).2 : Space))
          (D.framing r (dirParam (D.graph.dir r) t)) := by
      intro r J hJ hr
      have h1 : (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (R.band (𝓡 3) (slabChart a b) r u).proj) J t
          (1 : ℝ) : Space) = slabLinear a b (D.dirVel r (dirParam (D.graph.dir r) t)) :=
        (R.velocity_band (isEmbeddingOn_slabChart h) r (mem_univ _) hJ).trans
          (mfderiv_slabChart _ _)
      have h2 : ((R.band (𝓡 3) (slabChart a b) r t).2 : Space) =
          slabLinear a b (R.side r (dirParam (D.graph.dir r) t)) := mfderiv_slabChart _ _
      rw [h1, h2, slabVector_slabLinear h.ne, slabVector_slabLinear h.ne]
      rcases hr with hr | hr
      · have hp : Function.Periodic
            (fun s => det3 (D.dirVel r s) (R.side r s) (D.framing r s)) 1 := fun s => by
          simp only [RibbonGraphB.Diagram.dirVel, (D.annular_periodic r hr).2 s,
            R.side_periodic r hr s,
            RibbonGraphB.deriv_add_one_of_periodic (D.annular_periodic r hr).1 s]
        exact (RibbonSkein.OtherBridge.periodic_eq_fract hp _).symm ▸
          R.side_pos r _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · exact R.side_pos r _ (RibbonGraphB.dirParam_mem_Icc hr)
    rcases e with i | i
    · exact key (loopIndex D i).1 _ (uniqueMDiffWithinAt_univ 𝓘(ℝ)) (.inl (loopIndex D i).2)
    · exact key (edgeIndex D i).1 _ ((uniqueDiffOn_Icc zero_lt_one _ ht).uniqueMDiffWithinAt)
        (.inr ht)
  arrow_eq c := by
    have h1 := arrow_labellingEquivColouring (diagramLabelling D) c
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  isSameCoupon c := by
    have h1 := RibbonGraphB.Diagram.isSameCoupon_shear (R.isSquareShear.contDiff c)
      (R.isSquareShear.side c) (R.isSquareShear.pos c) (D.plaque c)
    have h2 : (fun q : unitSquare => slabInv a b ((isValid_slabPieces h R).toGraph.coupon c q)) =
        fun q : unitSquare => D.plaque c (shear (R.g c) q) :=
      funext fun q => RibbonSkein.OtherBridge.slabInv_slabChart h.ne _
    rw [h2]
    exact h1.symm

/-- **Every ribbon diagram over the square is a ribbon graph of the slab.** -/
theorem exists_slabMatch (h : a < b) (D : RibbonGraphB.Diagram A B) :
    ∃ G : Tangle V (CouponColour V), Nonempty (SlabMatch a b G D) := by
  obtain ⟨R⟩ := RibbonGraphB.Diagram.exists_realisation D
  exact ⟨_, ⟨slabMatch h R⟩⟩

/-- **A ribbon graph of space is a ribbon diagram from `A` to `B` over the square exactly when it
runs through the slab from `A` to `B`.** -/
theorem exists_diagram_iff (h : a < b) {G : Tangle V (CouponColour V)} :
    (∃ D : RibbonGraphB.Diagram A B, Nonempty (SlabMatch a b G D)) ↔ IsSlabGraph a b G A B :=
  ⟨fun ⟨_, ⟨m⟩⟩ => m.isSlabGraph h, fun hG => hG.exists_diagram h⟩

end Published2.Links.RibbonGraph

end
