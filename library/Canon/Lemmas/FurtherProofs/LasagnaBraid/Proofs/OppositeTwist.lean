/-
The full turn of opposite neighbours from those of strands of one direction.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Main
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.CapCup
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.LoopBraid

/-!
# The twist of opposite strands

Flatten the full turn of the two innermost opposite strands off the arc of a further pair; it
commutes with the cup of that pair.  Over a cap it is a loop round the feet of the cap, which
slides over the cap and disappears.  A cap after the cup is injective, so the full turn acts as the
identity, if the full turns of the strands against the component in the larger cable do.

## Main results

* `FurtherProofs.LasagnaBraid.classMap_neighbourTwist_eq_id_of_opposite`
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function
open Lasagna Lasagna.Cup

noncomputable section

namespace FurtherProofs.LasagnaBraid

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {l : Fin m}

open FurtherProofs.LasagnaBraid.Opposite in
/-- **The full turn of opposite neighbours acts as the identity** if in the cable with a further
pair those of the strands against the component do. -/
theorem classMap_neighbourTwist_eq_id_of_opposite (A : Theory.{v} R N) (T : Knot.Tube L)
    (hneg : ∀ i : Fin ((addPair k l).2 l + (addPair k l).1 l - 1),
      (i : ℕ) + 1 < (addPair k l).2 l → ∀ d,
        A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id)
    {i : Fin (k.2 l + k.1 l - 1)} (hi : (i : ℕ) + 1 = k.2 l) (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id := by
  have hn : 0 < k.2 l := by omega
  have hp : 0 < k.1 l := by have := i.2; omega
  have hn' : 0 < (addPair k l).2 l := by simp [addPair]
  have hp' : 0 < (addPair k l).1 l := by simp [addPair]
  let i' : Fin ((addPair k l).2 l + (addPair k l).1 l - 1) :=
    ⟨i + 1, by have := i.2; simp [addPair]; omega⟩
  have hi' : (i' : ℕ) + 1 = (addPair k l).2 l := by simp [i', addPair, ← hi]
  set P := innerPos hp with hPdef
  obtain ⟨β, hβ, hre, σ, hσ, hstep, hzero⟩ := exists_separation P
  obtain ⟨X, ν, δ₀, δ₁, hfit₁⟩ := exists_loopFit hp hn hβ
  -- the flattened full turn
  obtain ⟨η, hη, hstrip⟩ := exists_cupArc_strip k l (x := -(1 / 2)) (y := 1 / 2)
    (by have := Strand.copyRadius_lt hn; norm_num [copyRadius] at this ⊢; linarith)
    (by have := Strand.copyRadius_lt hp; norm_num [copyRadius] at this ⊢; linarith)
  set t : ℝ := min η 1
  have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hη one_pos, min_le_right _ _⟩
  let w : ℝ → ℂ := fun r => squeezeIm t (circlePlace (2 * (2 * r - 1)) / 2)
  have hw : ContDiff ℝ ∞ w := by
    have hz : ContDiff ℝ ∞ fun r : ℝ => circlePlace (2 * (2 * r - 1)) / 2 :=
      (((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))).mul contDiff_const).cexp).div_const 2
    exact Complex.equivRealProdCLM.symm.contDiff.comp ((Complex.reCLM.contDiff.comp hz).prodMk
      (contDiff_const.mul (Complex.imCLM.contDiff.comp hz)))
  let g : Strand k → ℝ → ℂ := fun c r =>
    if c = innerNeg hn then -(w r) else if c = P then w r else c.point
  have hgval : ∀ (c : Strand k) (u : unitInterval) (r : ℝ), 2 * r - 1 = u →
      g c r = (squeezePath ht (neighbourTwist l i) u).1 c := by
    intro c u r hr
    show g c r = squeezeIm t ((neighbourTwist l i u).1 c)
    rw [neighbourTwist_apply hp hn hi]
    simp only [g, w, hr, hPdef]
    split_ifs
    · apply Complex.ext <;> simp [squeezeIm]
    · rfl
    · exact (squeezeIm_of_im_eq_zero t (Strand.im_point _)).symm
  have hg₀ : IsBraidPath (1 : CablePerm k) g := by
    refine isBraidPath_of_mem (fun c => ?_) (fun c => ⟨?_, ?_⟩) fun r hr => ?_
    · show ContDiff ℝ ∞ fun r => if c = innerNeg hn then -(w r) else if c = P then w r else c.point
      split_ifs
      exacts [hw.neg, hw, contDiff_const]
    · rw [hgval c 0 (1 / 2) (by norm_num), Path.source]
      exact congrArg Strand.point (CablePerm.onStrands_one c)
    · rw [hgval c 1 1 (by norm_num), Path.target]
      rfl
    · let u : unitInterval := ⟨2 * r - 1, by linarith [hr.1], by linarith [hr.2]⟩
      simp only [hgval _ u r rfl]
      exact (squeezePath ht (neighbourTwist l i) u).2
  have hgtwist : Path.Homotopic.Quotient.mk hg₀.toPath =
      Path.Homotopic.Quotient.mk (neighbourTwist l i) := by
    rw [show hg₀.toPath = squeezePath ht (neighbourTwist l i) from Path.ext (funext fun u =>
      Subtype.ext (funext fun c => hgval c u _ (by ring))), mk_squeezePath]
  -- the time that stands still at both ends
  set φ : ℝ → ℝ := fun r => 1 / 2 + Real.smoothTransition (5 * (r - 3 / 5)) / 2
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const 2)
  have hmem : ∀ r, φ r ∈ Icc (1 / 2 : ℝ) 1 := fun r => by
    constructor <;> simp only [φ] <;>
      linarith [Real.smoothTransition.nonneg (5 * (r - 3 / 5)),
        Real.smoothTransition.le_one (5 * (r - 3 / 5))]
  have hφlow : ∀ r : ℝ, r ≤ 3 / 5 → φ r = 1 / 2 := fun r hr => by
    simp only [φ, Real.smoothTransition.zero_of_nonpos (show 5 * (r - 3 / 5) ≤ 0 by linarith),
      zero_div, add_zero]
  have hφhigh : ∀ r : ℝ, 4 / 5 ≤ r → φ r = 1 := fun r hr => by
    simp only [φ, Real.smoothTransition.one_of_one_le (show 1 ≤ 5 * (r - 3 / 5) by linarith)]
    norm_num
  obtain ⟨hv, hvq⟩ := hg₀.mk_comp_time hφ hmem (hφlow _ (by norm_num)) (hφhigh _ (by norm_num))
  set v : Strand k → ℝ → ℂ := fun c r => g c (φ r) with hvdef
  have hlow : ∀ c, ∀ r : ℝ, r ≤ 3 / 5 → v c r = c.point := fun c r hr => by
    simp only [hvdef, hφlow r hr, (hg₀.2.1 c).1]
  have hhigh : ∀ c, ∀ r : ℝ, 4 / 5 ≤ r → v c r = c.point := fun c r hr => by
    simp only [hvdef, hφhigh r hr, (hg₀.2.1 c).2, CablePerm.onStrands_one]
  have hconf : ∀ r, (fun c => v c r) ∈ strandConfigurations k := fun r =>
    hg₀.mem_strandConfigurations (hmem r)
  -- the window
  have havoid : ∀ c : Strand k, c.1 = l → ∀ r, g c r ∉ cupArc k l '' Icc 0 Real.pi := by
    intro c hc r
    have hz : ‖circlePlace (2 * (2 * r - 1)) / 2‖ = 1 / 2 := by
      rw [norm_div, norm_circlePlace]; norm_num
    have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans_eq hz)
    have him := abs_le.1 ((Complex.abs_im_le_norm _).trans_eq hz)
    have htη : t ≤ η := min_le_left _ _
    simp only [g, w]
    split_ifs
    · refine hstrip _ ⟨?_, ?_⟩ ?_ <;> simp only [squeezeIm, Complex.neg_re, Complex.neg_im]
      · linarith [hr.2]
      · linarith [hr.1]
      · nlinarith [him.2, ht.1]
    · refine hstrip _ ⟨?_, ?_⟩ ?_ <;> simp only [squeezeIm]
      · linarith [hr.1]
      · linarith [hr.2]
      · nlinarith [him.1, ht.1]
    · exact point_notMem_arc c hc
  obtain ⟨δ₂, hδ₂, -, hwin⟩ := exists_window P
    (G := ⋃ c ∈ {c : Strand k | c.1 = l}, g c '' Icc (1 / 2) 1)
    ((Set.toFinite _).isCompact_biUnion fun c _ =>
      isCompact_Icc.image (hg₀.1 c).continuous).isClosed
    (fun x hx hmem' => by
      simp only [mem_iUnion, mem_image] at hmem'
      obtain ⟨c, hc, r, -, e⟩ := hmem'
      refine havoid c hc r ?_
      rw [e]
      exact (strandPoint_image P).le (mem_image_of_mem _ hx)) hβ.1
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hfit₁.tail_mem.1 hδ₂
  have hδβ : δ ≤ β / 4 := (min_le_left _ _).trans hfit₁.tail_mem.2
  have hfit : LoopFit hp β X ν δ₀ δ := { hfit₁ with
    tail_mem := ⟨hδ, hδβ⟩
    cap := fun x hx => hfit₁.cap x ⟨hx.1, hx.2.trans (by linarith [min_le_left δ₁ δ₂])⟩ }
  have hoffg : ∀ c, c.1 = l → ∀ r ∈ Icc (1 / 2 : ℝ) 1, g c r ∉ window P δ := by
    rintro c hc r hr ⟨x, hx, e⟩
    have h2 := min_le_right δ₁ δ₂
    exact hwin _ ⟨x, ⟨by linarith [hx.1], by linarith [hx.2]⟩, e⟩
      (mem_iUnion₂.2 ⟨c, hc, r, hr, rfl⟩)
  have hoff : ∀ c, c.1 = l → ∀ r, v c r ∉ window P δ := fun c hc r => hoffg c hc _ (hmem r)
  have hc₀ : IsBraidPath (1 : CablePerm k) (Shape.constPath k) := isBraidPath_restStrands
  have hp₀ : ∀ c : Strand k, c.1 = l → ∀ r ∈ Icc (1 / 2 : ℝ) 1,
      Shape.constPath k c r ∉ window P δ := fun c hc r _ => by
    show c.point ∉ _
    rw [← hlow c 0 (by norm_num)]
    exact hoff c hc 0
  -- the braids of the cup
  have h1 := isBraidPath_extendPaths P hδ hβ hδβ hv (fun c hc r _ => hoff c hc r) (τ := 1)
    ⟨zero_le_one, le_rfl⟩
  have h0 := isBraidPath_extendPaths P hδ hβ hδβ hc₀ hp₀ (τ := 1) ⟨zero_le_one, le_rfl⟩
  have q0 : ∀ d, A.classMap T (Path.Homotopic.Quotient.mk h0.toPath) d =
      (1 : R) • LinearMap.id := by
    intro d
    rw [mk_extendPaths_eq P hδ hβ hδβ hc₀ hp₀, one_smul,
      ← Theory.classMap_refl (A := A) (T := T) (k := addPair k l) d]
    refine congrArg (fun q => A.classMap T (Path.Homotopic.Quotient.mk q) d)
      (Path.ext (funext fun u => Subtype.ext (funext fun b => ?_)))
    show extendPaths P (Shape.constPath k) _ _ b _ =
      ((1 : CablePerm (addPair k l)).onStrands b).point
    rw [CablePerm.onStrands_one, extendPaths_eq_addRestingPair P _
      (fun r => tailAt_zero P δ _ _ r) (fun r => tailAt_zero P δ _ _ r)]
    exact congrFun addRestingPair_point b
  have q1 : ∀ d, A.classMap T (Path.Homotopic.Quotient.mk h1.toPath) d =
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i')) d := by
    intro d
    have h' := isBraidPath_extendPaths P hδ hβ hδβ hg₀ hoffg (τ := 0) ⟨le_rfl, zero_le_one⟩
    obtain ⟨h'', hq⟩ := h'.mk_comp_time hφ hmem (hφlow _ (by norm_num)) (hφhigh _ (by norm_num))
    refine congrArg (fun q => A.classMap T q d) ((mk_extendPaths_eq P hδ hβ hδβ hv
      fun c hc r _ => hoff c hc r).trans
        ((congrArg Path.Homotopic.Quotient.mk ?_).trans (hq.trans ?_)))
    · refine Path.ext (funext fun u => Subtype.ext (funext fun b => ?_))
      show extendPaths P v _ _ b _ = extendPaths P g _ _ b (φ _)
      rw [extendPaths_eq_addRestingPair P _ (fun r => tailAt_zero P δ _ _ r)
        (fun r => tailAt_zero P δ _ _ r), extendPaths_eq_addRestingPair P _
        (fun r => tailAt_zero P δ _ _ r) (fun r => tailAt_zero P δ _ _ r)]
    · rw [← mk_squeezePath ht (neighbourTwist l i')]
      refine congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun u => Subtype.ext (funext fun b => ?_)))
      show extendPaths P g _ _ b _ = squeezeIm t ((neighbourTwist l i' u).1 b)
      rw [extendPaths_eq_addRestingPair P _ (fun r => tailAt_zero P δ _ _ r)
        (fun r => tailAt_zero P δ _ _ r), neighbourTwist_addPair i i' rfl]
      rcases Strand.old_or_born b with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · rw [addRestingPair_old, addRestingPair_old]
        exact hgval c u _ (by ring)
      · rw [addRestingPair_born, addRestingPair_born]
        exact (squeezeIm_of_im_eq_zero _ (Strand.im_point _)).symm
  -- the braids of the cap
  have hl := isBraidPath_halfTails P hδ hβ hδβ (isBraidPath_loopStrands hfit hβ hn hp' hn')
    (isOffTails_loopStrands hfit hβ hn) (τ := 1) ⟨zero_le_one, le_rfl⟩
  have hr₀ := isBraidPath_halfTails P hδ hβ hδβ hc₀
    (isOffTails_restStrands P (by linarith [hβ.2])) (τ := 1) ⟨zero_le_one, le_rfl⟩
  have ql : ∀ d, A.classMap T (Path.Homotopic.Quotient.mk hl.toPath) d =
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i')) d :=
    classMap_loopStrands hfit hβ hn hp' hn' hneg hi'
  have qr : ∀ d, A.classMap T (Path.Homotopic.Quotient.mk hr₀.toPath) d =
      (1 : R) • LinearMap.id := fun d => by
    rw [one_smul]
    exact classMap_restStrands P hδ hδβ hβ (isOffTails_restStrands P (by linarith [hβ.2])) d
  -- the diagrams
  obtain ⟨hinj, -⟩ := exists_zigzagDiagram P hβ hre A T hσ hstep hzero
  obtain ⟨C, hCb, hC⟩ := exists_capDiagram P hβ hre T hinj
  obtain ⟨D, hDb, hD⟩ := exists_cupDiagram P hβ hre T
  obtain ⟨E, hEb, hE⟩ := Shape.exists_strandDiagram T ⟨by norm_num, by norm_num⟩ v hv.1
    (Equiv.refl _) (fun _ => ⟨rfl, rfl⟩) (fun b => (hv.2.1 b).1)
    (fun b => (hv.2.1 b).2.trans (congrArg _ (CablePerm.onStrands_one b))) hv.2.2.2
  have diag : ∀ {γ : Strand (addPair k l) → ℝ → ℂ},
      IsBraidPath (1 : CablePerm (addPair k l)) γ →
      ∃ F : Diagram (fun _ : Unit => cable T (addPair k l)) (cable T (addPair k l)),
        (∀ x, (F.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
          F.surface.HasShape T (Shape.strands (addPair k l) γ (Icc (1 / 2) 1)) := fun h =>
    Shape.exists_strandDiagram T ⟨by norm_num, by norm_num⟩ _ h.1 (Equiv.refl _)
      (fun _ => ⟨rfl, rfl⟩) (fun b => (h.2.1 b).1)
      (fun b => (h.2.1 b).2.trans (congrArg _ (CablePerm.onStrands_one b))) h.2.2.2
  obtain ⟨E₁, hE₁b, hE₁⟩ := diag h1
  obtain ⟨E₀, hE₀b, hE₀⟩ := diag h0
  obtain ⟨F, hFb, hF⟩ := diag hl
  obtain ⟨F₀, hF₀b, hF₀⟩ := diag hr₀
  have e₀ := A.totalMap_strands_eq_smul h0 hE₀b hE₀ q0
  have f₀ := A.totalMap_strands_eq_smul hr₀ hF₀b hF₀ qr
  have eF : A.totalMap F = A.totalMap E₁ := DirectSum.linearMap_ext R fun d => LinearMap.ext
    fun x => by
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of]
      exact (A.totalMap_strands_apply hl hFb hF d x).trans ((congrArg
        (fun f : A.space (cable T (addPair k l)) d →ₗ[R] A.space (cable T (addPair k l)) d =>
          DirectSum.of (fun p => A.space (cable T (addPair k l)) p) d (f x))
        ((ql d).trans (q1 d).symm)).trans (A.totalMap_strands_apply h1 hE₁b hE₁ d x).symm)
  simp only [halfTails, tailAt_one] at hF hF₀
  rw [tailAt_one] at hE₁ hE₀
  have key := totalMap_cup_comm P hδ hβ hδβ hre A hv.1 hlow hhigh hconf hoff hDb hD hEb hE
    hE₀b hE₀ hE₁b hE₁
  have slide := totalMap_cap_comp_loop (hn := hn) hfit hβ hre hinj A hCb hC hFb hF hF₀b hF₀
  rw [e₀, one_smul, LinearMap.id_comp] at key
  rw [f₀, one_smul, LinearMap.comp_id, eF] at slide
  refine LinearMap.ext fun x =>
    DirectSum.of_injective (β := fun p => A.space (cable T k) p) d ?_
  rw [← hgtwist, ← hvq, ← A.totalMap_strands_apply hv hEb hE, LinearMap.id_apply]
  refine injective_totalMap_cap_comp_cup P hβ hre A hσ hstep hzero hDb hD hCb hC ?_
  rw [← LinearMap.comp_apply, LinearMap.comp_assoc, key, ← LinearMap.comp_assoc, slide]

end FurtherProofs.LasagnaBraid

end
