import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.LinkingExponents
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LayoutGenerators
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LayoutLoops

/-!
# The reading of the plane of a layout

A marking of the surface at a point of the layout plane that reads the moved lassos as the sides
reads the loops in the plane less the open discs in the sides, as the moved lassos generate them
and the sides are free.  So the words of these loops are well defined, the exponents of a word
are the turns round the centres and a loop round a rim is a conjugate of its letter.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.im_increment_sub_conj`: moved loops turn as
  often round a point.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_wordReading`: the words.
  -/

noncomputable section

open Set FloerAnalysis FloerAnalysis.Increment FundamentalGroup

open Path.Homotopic.Quotient (mk)

open scoped Manifold ContDiff Topology unitInterval Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- A loop moved back along a path. -/
theorem mulEquivOfPath_symm_fromPath {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (l : Path y y) : (fundamentalGroupMulEquivOfPath p).symm (fromPath (mk l)) =
      fromPath (mk (p.trans (l.trans p.symm))) := by
  have h : fromPath (mk (p.trans (l.trans p.symm))) =
      fundamentalGroupMulEquivOfPath p.symm (fromPath (mk l)) := by
    rw [fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
    rfl
  have h' := fundamentalGroupMulEquivOfPath_symm_apply p.symm (fromPath (mk l))
  rw [Path.symm_symm] at h'
  rw [MulEquiv.symm_apply_eq, h]
  exact h'.symm

/-- A loop tied to the base point represents what it represents. -/
theorem representsLoop_tie {ι : Type*} [Finite ι] {P : ι → ℂ} {r : ι → ℝ}
    (hP : ∀ q, (P q).im = 0) (o : LinePlane.halfPlane P r 1) {a : LinePlane.halfPlane P r 1}
    (l : Path.Homotopic.Quotient (a : ↥(holedPlane P r)) a) {γ : C(Circle, ↥(holedPlane P r))}
    (hl : RepresentsLoop (fromPath l) γ) : RepresentsLoop (LinePlane.tie hP o l) γ := by
  obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective (LinePlane.arc hP (.inl rfl) o a)
  have hback : LinePlane.arc hP (.inl rfl) a o = mk q.symm := by
    rw [← LinePlane.arc_symm hP (.inl rfl) o a, ← hq, Path.Homotopic.Quotient.mk_symm]
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective l
  refine (representsLoop_mulEquivOfPath_iff q).1 ?_
  convert hl using 1
  rw [← MulEquiv.eq_symm_apply, mulEquivOfPath_symm_fromPath, LinePlane.tie, ← hq, hback,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- **A moved loop turns as often round a point off the plane.** -/
theorem im_increment_sub_conj {K : Set ℂ} {c : ℂ} (hc : c ∉ K) {x y : K} (g : Path x y)
    (l : Path y y) :
    (increment (fun t => ((g.trans (l.trans g.symm)).extend t : ℂ) - c) 0 1).im =
      (increment (fun t => (l.extend t : ℂ) - c) 0 1).im := by
  have h0 : ∀ w : K, (w : ℂ) - c ≠ 0 := fun w h => hc (sub_eq_zero.1 h ▸ w.2)
  let u : C(K, Circle) := ⟨fun w => ⟨((w : ℂ) - c) / ‖(w : ℂ) - c‖,
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 w))])⟩,
    Continuous.subtype_mk ((continuous_subtype_val.sub continuous_const).div
      (Complex.continuous_ofReal.comp (continuous_subtype_val.sub continuous_const).norm)
      fun w => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 w))) _⟩
  have key : ∀ {a b : K} (η : Path a b),
      (increment (fun t => (η.extend t : ℂ) - c) 0 1).im = (turns u η.extend).im :=
      fun {a b} η => by
    have hη : Continuous fun t => (η.extend t : ℂ) - c :=
      (continuous_subtype_val.comp η.continuous_extend).sub continuous_const
    have hn : Continuous fun t => ((‖(η.extend t : ℂ) - c‖ : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hη.norm
    have e : increment (fun t => ((‖(η.extend t : ℂ) - c‖ : ℝ) : ℂ)) 0 1 =
        ((Real.log ‖(η.extend 1 : ℂ) - c‖ - Real.log ‖(η.extend 0 : ℂ) - c‖ : ℝ) : ℂ) :=
        by
      rw [increment_eq (L := fun t => ((Real.log ‖(η.extend t : ℂ) - c‖ : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp
          (hη.norm.log fun t => norm_ne_zero_iff.2 (h0 _))).continuousOn fun t _ => by
          rw [← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 (h0 _))]]
      push_cast
      rfl
    rw [increment_congr (g := fun t =>
        ((‖(η.extend t : ℂ) - c‖ : ℝ) : ℂ) * (u (η.extend t) : ℂ)) fun t _ =>
          (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 _)))).symm,
      increment_mul hn.continuousOn
        (fun t _ => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 _)))
        (g := fun t => (u (η.extend t) : ℂ))
        (continuous_subtype_val.comp (u.continuous.comp η.continuous_extend)).continuousOn
        (fun t _ => Circle.coe_ne_zero _), Complex.add_im, e, Complex.ofReal_im, zero_add]
    rfl
  have hrefl : turns u g.extend + turns u g.symm.extend = 0 := by
    rw [← turns_trans, turns_eq_of_homotopic u
      (γ' := Path.refl x) ⟨(Path.Homotopy.reflTransSymm g).symm⟩,
      turns_eq_of_lift (F := fun _ => Complex.arg (u x : ℂ)) continuousOn_const fun t _ =>
        (show u ((Path.refl x).extend t) = u x by simp).trans (Circle.exp_arg _).symm]
    simp
  rw [key, key, turns_trans, turns_trans]
  simp only [Complex.add_im]
  have := congrArg Complex.im hrefl
  simp only [Complex.add_im, Complex.zero_im] at this
  linarith

namespace LineLayout

open LinePlane

open Path.Homotopic.Quotient renaming mk → pathClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} [NeZero n]
  {z : S} {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

omit [NeZero n] in
/-- The centres are off the plane less the open discs. -/
theorem centre_notMem (q : Fin (n * 2)) : L.centre q ∉ holedPlane L.centre L.radius := fun h => by
  have := h q
  rw [sub_self, norm_zero] at this
  linarith [L.radius_pos q]

omit [NeZero n] in
/-- The circle round a rim from its point in a direction. -/
def rimCircle (q : Fin (n * 2)) (v : Circle) : C(Circle, ↥(holedPlane L.centre L.radius)) :=
  ⟨fun u => ⟨L.centre q + L.radius q * (v * u : Circle),
    rim_mem_holedPlane L.radius_pos L.separated q (v * u)⟩, by fun_prop⟩

omit [NeZero n] in
/-- Circles round one rim are homotopic. -/
theorem rimCircle_homotopic (q : Fin (n * 2)) (θ θ' : ℝ) :
    (L.rimCircle q (Circle.exp θ)).Homotopic (L.rimCircle q (Circle.exp θ')) :=
  ⟨{ toFun := fun x => L.rimCircle q (Circle.exp ((1 - (x.1 : ℝ)) * θ + x.1 * θ')) x.2
     continuous_toFun := by
       refine Continuous.subtype_mk ?_ _
       fun_prop
     map_zero_left := fun u => by simp
     map_one_left := fun u => by simp }⟩

/-- **A lasso represents its rim.** -/
theorem representsLoop_widen_lasso (q : Fin (n * 2)) :
    RepresentsLoop (FundamentalGroup.map L.widen L.summit (L.lasso q))
      (L.rimCircle q (Circle.exp (π / 2))) := by
  set γ := L.rimCircle q (Circle.exp (π / 2)) with hγ
  have hre : L.centre q = ((L.centre q).re : ℂ) := Complex.ext (by simp) (by simp [L.centre_im])
  have hval : ∀ x : ℝ, (γ (Circle.exp x) : ℂ) =
      (L.centre q).re + L.radius q * Complex.exp ((π / 2 + x : ℝ) * Complex.I) := fun x => by
    show L.centre q + (L.radius q : ℂ) * ((Circle.exp (π / 2) * Circle.exp x : Circle) : ℂ) = _
    rw [← Circle.exp_add, Circle.coe_exp, ← hre]
  let top : halfPlane L.centre L.radius 1 := ⟨γ 1, by
    show 0 ≤ 1 * ((γ 1 : ℂ)).im
    rw [← Circle.exp_zero, hval]
    simp [(L.radius_pos q).le]⟩
  have htie : tie L.centre_im L.closedSummit (a := top) (pathClass (circleLoop γ)) =
      FundamentalGroup.map L.widen L.summit (L.lasso q) := by
    rw [L.widen_lasso]
    refine tie_circle_eq_span L.centre_im L.closedSummit (c := (L.centre q).re)
      (L.radius_pos q).le (fun θ => ?_) (a := top) (circleLoop γ)
      ⟨fun t : I => π / 2 + 2 * π * (t : ℝ), by fun_prop⟩
      ⟨by simp; positivity, by simp; linarith [Real.pi_pos]⟩ (by simp)
      (fun t => (hval _).trans (by simp)) ?_ ?_
    · have h := (γ (Circle.exp (θ - π / 2))).2
      rwa [hval, add_sub_cancel] at h
    · show L.centre q + ((-L.radius q : ℝ) : ℂ) = _
      conv_lhs => rw [hre]
      push_cast
      ring
    · show L.centre q + ((L.radius q : ℝ) : ℂ) = _
      conv_lhs => rw [hre]
      push_cast
      ring
  rw [← htie]
  exact representsLoop_tie L.centre_im L.closedSummit (a := top) _ (representsLoop_circleClass γ)

/-- **The moved lassos generate** the loops of the layout. -/
theorem closure_sideLasso : Subgroup.closure (range L.sideLasso) = ⊤ := by
  set G := Subgroup.closure (range L.sideLasso)
  have hmem : ∀ k, L.sideLasso k ∈ G := fun k => Subgroup.subset_closure ⟨k, rfl⟩
  have hspan : ∀ (m : ℕ) (hm : m < n), L.spanA ⟨m, hm⟩ ∈ G := by
    intro m
    induction m with
    | zero => exact fun hm => L.sideLasso_zero ▸ hmem _
    | succ m ih =>
      intro hm
      rw [← L.spanA_mul_sideLasso (i := ⟨m, by omega⟩) (j := ⟨m + 1, hm⟩) rfl]
      exact G.mul_mem (ih _) (hmem _)
  rw [eq_top_iff, ← L.closure_lassos, Subgroup.closure_le]
  rintro _ ⟨k, rfl⟩
  set s := L.spanA (finProdFinEquiv.symm k).1 with hs
  rw [show L.lasso k = s * L.sideLasso k * s⁻¹ by rw [sideLasso, ← hs]; group]
  exact G.mul_mem (G.mul_mem (hspan _ (finProdFinEquiv.symm k).1.2) (hmem k))
    (G.inv_mem (hspan _ (finProdFinEquiv.symm k).1.2))

/-- **The words of a layout.**  A marking at a point of the layout plane that reads the moved
lassos as the sides reads the loops of the plane less the open discs as their words in the sides:
the exponents are the turns, a rim is a conjugate of its letter and every letter is the word of a
loop off the rims. -/
theorem exists_wordReading (o' : ↥L.widePlane) (p : Path o' (L.summit : ↥L.widePlane))
    (E : FundamentalGroup ↥({z}ᶜ : Set S) (L.surfaceMap o') →* FreeGroup (Fin n ⊕ Fin n))
    (hE : ∀ k, E ((fundamentalGroupMulEquivOfPath (p.map L.surfaceMap.continuous)).symm
      (L.lassoHom (L.sideLasso k))) = sideWord k) :
    ∃ word : FundamentalGroup ↥(holedPlane L.centre L.radius) (L.widen o') →*
        FreeGroup (Fin (n * 2)),
      (∀ l, E (FundamentalGroup.map
          (L.toCutDrawing.glueMap L.circle_continuous L.base_notMem) (L.widen o') l) =
        sideHom n (word l)) ∧
      (∀ (l : Path (L.widen o') (L.widen o')) (q : Fin (n * 2)),
        (letterExp (word (fromPath (pathClass l))) q : ℝ) * (2 * π) =
          (increment (fun t => ((l.extend t : ↥(holedPlane L.centre L.radius)) : ℂ) -
            L.centre q) 0 1).im) ∧
      (∀ (q : Fin (n * 2)) (b : ↥(holedPlane L.centre L.radius)) (p : Path (L.widen o') b)
        (rim : Path b b) (θ : ℝ),
        (∀ t, (rim t : ℂ) = L.centre q + L.radius q * Circle.exp (θ + 2 * π * (t : ℝ))) →
        IsConj (word (fromPath (pathClass (p.trans (rim.trans p.symm))))) (FreeGroup.of q)) ∧
      ∀ k, ∃ l : Path (L.widen o') (L.widen o'),
        (∀ t q, L.radius q < ‖(l t : ℂ) - L.centre q‖) ∧
          word (fromPath (pathClass l)) = FreeGroup.of k := by
  set pw := p.map L.widen.continuous
  let ψ : FreeGroup (Fin (n * 2)) →* FundamentalGroup ↥(holedPlane L.centre L.radius)
      (L.widen L.summit) :=
    (FundamentalGroup.map L.widen L.summit).comp (FreeGroup.lift L.sideLasso)
  let T : FreeGroup (Fin (n * 2)) →* FundamentalGroup ↥(holedPlane L.centre L.radius)
      (L.widen o') := (fundamentalGroupMulEquivOfPath pw).symm.toMonoidHom.comp ψ
  have hψ : ∀ k, ψ (FreeGroup.of k) = FundamentalGroup.map L.widen L.summit (L.sideLasso k) :=
    fun k => by
      show FundamentalGroup.map L.widen L.summit (FreeGroup.lift L.sideLasso (FreeGroup.of k)) = _
      rw [FreeGroup.lift_apply_of]
  let M : FundamentalGroup ↥(holedPlane L.centre L.radius) (L.widen o') →*
      FreeGroup (Fin n ⊕ Fin n) := E.comp (FundamentalGroup.map L.closedMap (L.widen o'))
  have hMT : ∀ y, M (T y) = sideHom n y := fun y =>
    DFunLike.congr_fun (f := M.comp T) (FreeGroup.ext_hom _ _ fun k => by
      rw [sideHom_of, ← hE k]
      refine congrArg E ((MulEquiv.eq_symm_apply _).2 ?_)
      have h := map_fundamentalGroupMulEquivOfPath L.closedMap pw (T (FreeGroup.of k))
      rw [show fundamentalGroupMulEquivOfPath pw (T (FreeGroup.of k)) =
          FundamentalGroup.map L.widen L.summit (L.sideLasso k) from
            ((fundamentalGroupMulEquivOfPath pw).apply_symm_apply _).trans
              (hψ k),
        ← map_comp_apply] at h
      exact h.symm) y
  have hT : Function.Bijective T := by
    refine ⟨fun y y' e => sideHom_injective (by rw [← hMT, ← hMT, e]), ?_⟩
    refine (fundamentalGroupMulEquivOfPath pw).symm.surjective.comp
      (L.bijective_map_widen.2.comp (MonoidHom.range_eq_top.1 ?_))
    rw [FreeGroup.range_lift_eq_closure, L.closure_sideLasso]
  let W := (MulEquiv.ofBijective T hT).symm
  have hW : ∀ y, W (T y) = y := (MulEquiv.ofBijective T hT).symm_apply_apply
  refine ⟨W.toMonoidHom, fun l => ?_, fun l q => ?_, fun q b p' rim θ hrim => ?_, fun k => ?_⟩
  · obtain ⟨y, rfl⟩ := hT.2 l
    show M (T y) = sideHom n (W (T y))
    rw [hMT, hW]
  · obtain ⟨χ₀, hχ, hχ₀⟩ := L.exists_turnsHom q
    let χ : FundamentalGroup ↥(holedPlane L.centre L.radius) (L.widen L.summit) →*
        Multiplicative ℤ := χ₀
    have hχl : ∀ k, χ (FundamentalGroup.map L.widen L.summit (L.lasso k)) =
        Multiplicative.ofAdd (if k = q then 1 else 0) := hχ₀
    obtain ⟨y, hy⟩ := hT.2 (fromPath (pathClass l))
    show (letterExp (W (fromPath (pathClass l))) q : ℝ) * _ = _
    rw [← hy, hW]
    have hexp : ∀ y, (χ (ψ y)).toAdd = letterExp y q := fun y => by
      induction y using FreeGroup.induction_on with
      | C1 => rw [map_one, map_one]; simp
      | of k =>
        rw [hψ, sideLasso, map_mul (FundamentalGroup.map L.widen _),
          map_mul (FundamentalGroup.map L.widen _), map_inv (FundamentalGroup.map L.widen _),
          map_mul χ, map_mul χ, map_inv χ, hχl]
        simp [eq_comm]
      | inv_of k hk => rw [map_inv, map_inv, toAdd_inv, hk]; simp
      | mul v w hv hw => rw [map_mul, map_mul, toAdd_mul, hv, hw]; simp
    have he : ψ y = fromPath (pathClass (pw.symm.trans (l.trans pw.symm.symm))) := by
      rw [← mulEquivOfPath_symm_fromPath, ← hy, MulEquiv.eq_symm_apply]
      have e : fundamentalGroupMulEquivOfPath pw (T y) = ψ y :=
        (fundamentalGroupMulEquivOfPath pw).apply_symm_apply (ψ y)
      have h := fundamentalGroupMulEquivOfPath_symm_apply pw (T y)
      rw [e] at h
      exact h
    rw [← hexp, he]
    refine (hχ _).trans ?_
    exact im_increment_sub_conj (L.centre_notMem q) pw.symm l
  · have h₁ : RepresentsLoop (fromPath (pathClass (p'.trans (rim.trans p'.symm))))
        (L.rimCircle q (Circle.exp θ)) := by
      rw [← mulEquivOfPath_symm_fromPath]
      refine (representsLoop_mulEquivOfPath_iff p').1 ?_
      rw [MulEquiv.apply_symm_apply]
      refine representsLoop_fromPath rim _ fun t => Subtype.ext ?_
      show L.centre q + (L.radius q : ℂ) * _ = _
      rw [hrim t, ← Circle.exp_add]
    have h₂ : RepresentsLoop (T (FreeGroup.of q)) (L.rimCircle q (Circle.exp θ)) := by
      refine RepresentsLoop.of_homotopic ?_ (L.rimCircle_homotopic q (π / 2) θ)
      refine (representsLoop_mulEquivOfPath_iff pw).1 ?_
      show RepresentsLoop (fundamentalGroupMulEquivOfPath pw
        ((fundamentalGroupMulEquivOfPath pw).symm (ψ (FreeGroup.of q)))) _
      rw [MulEquiv.apply_symm_apply]
      rw [hψ, sideLasso, map_mul, map_mul, map_inv]
      simpa using (L.representsLoop_widen_lasso q).conj
        (FundamentalGroup.map L.widen L.summit (L.spanA (finProdFinEquiv.symm q).1))⁻¹
    have h := W.toMonoidHom.map_isConj (h₁.isConj h₂)
    rwa [show W.toMonoidHom (T (FreeGroup.of q)) = FreeGroup.of q from hW _] at h
  · obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (L.sideLasso k))
    refine ⟨(p.trans (l.trans p.symm)).map L.widen.continuous, fun t q => ?_, ?_⟩
    · have h := ((p.trans (l.trans p.symm)) t).2 q
      exact lt_of_lt_of_le (by unfold wide; linarith [L.gap_pos]) h
    · show W (fromPath (pathClass ((p.trans (l.trans p.symm)).map L.widen.continuous))) = _
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm, ← mulEquivOfPath_symm_fromPath]
      refine Eq.trans (congrArg W ?_) (hW _)
      show _ = (fundamentalGroupMulEquivOfPath pw).symm (ψ (FreeGroup.of k))
      refine congrArg _ ?_
      rw [hψ, ← show fromPath (pathClass l) = L.sideLasso k from congrArg fromPath hl]
      rfl

end LineLayout

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
