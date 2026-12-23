/-
Diffeomorphisms before and after surgery on a circle, compared on loops.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ClassLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts

/-!
# Diffeomorphisms after surgery, on loops

A diffeomorphism of a based surface that keeps a circle acts on the loops of the surface after
surgery. This action does not change under isotopies.

## Main definition

* `FurtherProofs.FloerNaturality.Cut.ActsAs`: on loops a diffeomorphism is another one after
  surgery.

## Main results

* `FurtherProofs.FloerNaturality.Cut.actsAs_of_notMem`: diffeomorphisms that agree off a closed
  set which loops can avoid;
* `FurtherProofs.FloerNaturality.Cut.ActsAs.loops_eq`: the action depends only on the action of
  the diffeomorphism on loops before surgery.
-/

noncomputable section

open Set Canon FundamentalGroup
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {K : Cut F'} {β : Diffeo F K.base} {g g' : Diffeo F' F'}
  {h h' : Diffeo F F}

/-- On loops the diffeomorphism `g`, which keeps the circle of the cut, is the diffeomorphism `h` of
the surface after surgery: every class of loops contains a loop that comes from one off the circle
so that the image of the latter gives the image of the class. -/
structure Cut.ActsAs (K : Cut F') (β : Diffeo F K.base) (g : Diffeo F' F') (h : Diffeo F F) :
    Prop where
  image_curve : g '' K.curve.range = K.curve.range
  exists_loop (x : FundamentalGroup F F.point) :
    ∃ (p : Path F'.point F'.point) (q q' : Path F.point F.point), fromPath (.mk q) = x ∧
      fromPath (.mk q') = h.loops x ∧
      ∀ t, p t ∉ K.curve.range ∧ β (q t) = K.cap.toFun (p t) ∧ β (q' t) = K.cap.toFun (g (p t))

/-- **Diffeomorphisms that agree off a closed set**, which loops can avoid. -/
theorem Cut.actsAs_of_notMem (hg : g '' K.curve.range = K.curve.range) {D : Set F}
    (hD : IsClosed D) (hD' : ∀ x : FundamentalGroup F F.point,
      ∃ q : Path F.point F.point, fromPath (.mk q) = x ∧ ∀ t, q t ∉ D)
    (hh : ∀ x ∉ D, ∀ y ∉ K.curve.range, β x = K.cap.toFun y → β (h x) = K.cap.toFun (g y)) :
    K.ActsAs β g h where
  image_curve := hg
  exists_loop x := by
    obtain ⟨q, rfl, hq⟩ := hD' x
    have hβ : ∀ x, β.symm (β x) = x := β.toDiffeomorph.symm_apply_apply
    have hβ' : ∀ x, β (β.symm x) = x := β.toDiffeomorph.apply_symm_apply
    obtain ⟨p, q', H, hp, hq', hH⟩ := K.exists_homotopy_off
      (hD.preimage β.symm.toDiffeomorph.continuous)
      ((q.map β.toDiffeomorph.continuous).cast β.map_point.symm β.map_point.symm)
      fun t h => hq t (hβ (q t) ▸ h)
    let q₁ : Path F.point F.point := (q'.map β.symm.toDiffeomorph.continuous).cast
      β.symm.map_point.symm β.symm.map_point.symm
    have e : fromPath (.mk q₁) = fromPath (.mk q) := by
      refine (β.symm.loops_mk q').symm.trans ?_
      rw [← Path.Homotopic.Quotient.eq.2 ⟨H⟩]
      exact β.symm.loops_eq fun t => (hβ _).symm
    refine ⟨p, q₁, (q₁.map h.toDiffeomorph.continuous).cast h.map_point.symm h.map_point.symm, e,
      (h.loops_mk q₁).symm.trans (congrArg h.loops e), fun t => ⟨hp t, ?_, hh _ ?_ _ (hp t) ?_⟩⟩
    · exact (hβ' _).trans (hq' t)
    · have := hH (1, t)
      rwa [H.apply_one] at this
    · exact (hβ' _).trans (hq' t)

/-- A diffeomorphism acts as the one that it induces. -/
theorem Cut.Induces.actsAs (hg : K.Induces K g (β.symm.trans (h.trans β))) : K.ActsAs β g h :=
  Cut.actsAs_of_notMem hg.image_curve isClosed_empty
    (fun x => let ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective x; ⟨q, hq, fun _ => id⟩)
    fun x _ y hy hxy => by
      rw [← hg.apply_toFun y hy, ← hxy]
      exact congrArg (β ∘ h) (β.toDiffeomorph.symm_apply_apply x).symm

/-- **The action after surgery** depends only on the action before surgery. -/
theorem Cut.ActsAs.loops_eq (H : K.ActsAs β g h) (H' : K.ActsAs β g' h') (hg : g.loops = g'.loops) :
    h.loops = h'.loops := by
  obtain ⟨e⟩ := K.nonempty_dual
  obtain ⟨ρ, hρ, -⟩ := e.exists_lifts (MonoidHom.id _)
  -- the value of the image of a loop
  have key : ∀ {g : Diffeo F' F'} {h : Diffeo F F}, K.ActsAs β g h →
      ∀ {p : Path F'.point F'.point} {q : Path F.point F.point}, (∀ t, p t ∉ K.curve.range) →
      (∀ t, β (q t) = K.cap.toFun (g (p t))) →
      ρ (g.loops (fromPath (.mk p))) = β.loops (fromPath (.mk q)) := by
    intro g h H p q hp hpq
    let p₁ : Path F'.point F'.point :=
      (p.map g.toDiffeomorph.continuous).cast g.map_point.symm g.map_point.symm
    have hp₁ : ∀ t, p₁ t ∉ K.curve.range := fun t ht => by
      rw [← H.image_curve] at ht
      exact hp t (g.toDiffeomorph.injective.mem_set_image.1 ht)
    rw [g.loops_eq (p' := p₁) fun _ => rfl, hρ.apply_eq p₁ (K.loop p₁ hp₁) hp₁ fun _ => rfl]
    exact (β.loops_eq fun t => (hpq t).symm).symm
  refine MonoidHom.ext fun x => ?_
  obtain ⟨p, q, r, rfl, hr, h1⟩ := H.exists_loop x
  obtain ⟨p', q', r', hq, hr', h2⟩ := H'.exists_loop (fromPath (.mk q))
  have hM := Cut.mem_of_homotopic (M := (ρ.comp g.loops).ker) inferInstance
    ((Body.bounds_comap_iff inferInstance g H.image_curve).2 hρ.bounds) (fun t => (h1 t).1)
    (fun t => (h2 t).1) (q := K.loop p fun t => (h1 t).1) (q' := K.loop p' fun t => (h2 t).1)
    (fun _ => rfl) (fun _ => rfl) (Path.Homotopic.Quotient.exact ?_)
  · rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, MonoidHom.comp_apply,
      MonoidHom.comp_apply, key H (fun t => (h1 t).1) fun t => (h1 t).2.2, hg,
      key H' (fun t => (h2 t).1) fun t => (h2 t).2.2, hr, hr'] at hM
    have hβ := fun x => DFunLike.congr_fun β.loops_symm_comp x
    exact (hβ _).symm.trans ((congrArg β.symm.loops hM.symm).trans (hβ _))
  · have hb : ∀ {p : Path F'.point F'.point} {q : Path F.point F.point}
        (hp : ∀ t, p t ∉ K.curve.range), (∀ t, β (q t) = K.cap.toFun (p t)) →
        fromPath (.mk (K.loop p hp)) = β.loops (fromPath (.mk q)) := fun hp hq =>
      (β.loops_eq fun t => (hq t).symm).symm
    exact (hb _ fun t => (h1 t).2.1).trans ((congrArg β.loops hq.symm).trans
      (hb _ fun t => (h2 t).2.1).symm)

end FurtherProofs.FloerNaturality

end
