/-
Births on the side of the first and of the second handlebody.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Arrows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.HandleSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SmallHandle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.CrossedBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.CrossedCuts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.LoopAction

/-!
# Births on either side

When a handle is added to a pair of handlebodies by a bend, its two circles can be exchanged in the
second handlebody or in the first one.  Either way there is a morphism from the complex of the pair
to that of the pair with one more handle on both sides.  The two morphisms differ by an endomorphism
of the first complex.  It is the same for all handles, and it commutes with surgeries on the second
handlebody.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.BirthsAgree.exists_birth_map`: births are natural.
* `FurtherProofs.FloerNaturality.SurgeryTheory.exists_comparesBirths`: the endomorphisms.
-/

noncomputable section

open CategoryTheory Set Canon FundamentalGroup
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

/-- Isotopies do not change the closed curves of dual circles. -/
theorem Cut.Dual.near_of_isTrivial {K : Cut F} {e e' : K.Dual} {X : Body K.base} (hX : X.Normal)
    {k : Diffeo F F} (hk : k.IsTrivial) (he : k '' e.curve.range = e'.curve.range) :
    e.Near X e' := by
  obtain ⟨ρ, hρ, hρe⟩ := e.exists_lifts (QuotientGroup.mk' X)
  have hA : K.Adds X K.curve K.curve.range ρ.ker := ⟨hρ.bounds, fun p q hp hq => by
    rw [MonoidHom.mem_ker, hρ.apply_eq p q hp hq]
    exact QuotientGroup.eq_one_iff _⟩
  have h := (Body.bounds_comap_iff (V := ρ.ker) inferInstance k he).1
  rw [Diffeo.loops_of_isTrivial hk, Subgroup.comap_id] at h
  exact hA.near inferInstance hρe (h hρe)

/-- The image of a pair depends on the action of the diffeomorphism on loops only. -/
theorem PairTheory.move_eq_of_loops (T : PairTheory) {g g' : Diffeo F F'} (hg : g.loops = g'.loops)
    (P : T.Pair F) : T.move g P = T.move g' P := by
  have e : g.trans (g.symm.trans g') = g' :=
    Diffeo.ext fun x => congrArg g' (g.toDiffeomorph.symm_apply_apply x)
  rw [← e, T.move_trans, T.move_of_isTrivial _ (Diffeo.isTrivial_symm_trans hg)]

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C}

/-- The isomorphism of a diffeomorphism depends on its action on loops only. -/
theorem map_eq_of_loops {g g' : Diffeo F F'} (hg : g.loops = g'.loops) {P : T.Pair F}
    {P' : T.Pair F'} (h : T.move g P = P') (h' : T.move g' P = P') : T.map g h = T.map g' h' := by
  have ht := Diffeo.isTrivial_symm_trans hg
  have e : g.trans (g.symm.trans g') = g' :=
    Diffeo.ext fun x => congrArg g' (g.toDiffeomorph.symm_apply_apply x)
  have h₁ := T.map_trans g (g.symm.trans g') h (T.move_of_isTrivial _ ht P') (e.symm ▸ h')
  rw [T.map_of_isTrivial _ ht, Iso.trans_refl] at h₁
  rw [h₁]
  simp only [e]

/-- **Births are natural** for diffeomorphisms that carry the two circles of a handle along. -/
theorem BirthsAgree.exists_birth_map (hB : T.BirthsAgree) {K : Cut F} {K' : Cut F'}
    {g : Diffeo F F'} (hg : g '' K.curve.range = K'.curve.range) {e : K.Dual} {e' : K'.Dual}
    (he : g '' e.curve.range = e'.curve.range) : ∃ h : Diffeo K.base K'.base,
      (∀ {p : Path F.point F.point} {q : Path K.base.point K.base.point}
        {q' : Path K'.base.point K'.base.point}, (∀ t, p t ∉ K.curve.range) →
        (∀ t, q t = K.cap.toFun (p t)) → (∀ t, q' t = K'.cap.toFun (g (p t))) →
          h.loops (fromPath (.mk q)) = fromPath (.mk q')) ∧
      ∀ P : T.Pair K.base, ∃ hP : T.move g (T.sum K P) = T.sum K' (T.move h P),
        T.birth K e P ≫ (T.map g hP).hom = (T.map h rfl).hom ≫ T.birth K' e' (T.move h P) := by
  obtain ⟨k, h, hk, -, hK⟩ := Cut.exists_induces g hg isOpen_univ (subset_univ _)
  refine ⟨h, fun {p q q'} hp hq hq' => ?_, fun P => ?_⟩
  · obtain ⟨ρ, hρ, -⟩ := e'.exists_lifts (MonoidHom.id _)
    have hp' : ∀ {f : Diffeo F F'}, f '' K.curve.range = K'.curve.range → ∀ t,
        (p.map f.toDiffeomorph.continuous).cast f.map_point.symm f.map_point.symm t ∉
          K'.curve.range := fun {f} hf t ht => by
      rw [← hf] at ht
      exact hp t (f.toDiffeomorph.injective.mem_set_image.1 ht)
    rw [h.loops_eq (p' := K'.loop _ (hp' hK.image_curve)) fun t => by
        rw [hq]
        exact (hK.apply_toFun _ (hp t)).symm]
    have h₁ := hρ.apply_eq _ (K'.loop _ (hp' hK.image_curve)) (hp' hK.image_curve) fun _ => rfl
    have h₂ := hρ.apply_eq _ q' (hp' hg) hq'
    refine h₁.symm.trans ((congrArg ρ ?_).trans h₂)
    rw [← Diffeo.loops_mk, ← Diffeo.loops_mk, Diffeo.loops_trans, Diffeo.loops_of_isTrivial hk]
    rfl
  · obtain ⟨e₁, he₁⟩ := e.exists_image_of_image_curve hK.image_curve
    have hn : e'.Near (T.upper (T.move h P)) e₁ := by
      obtain ⟨-, -, -, -, -, hX, -⟩ := T.exists_system (T.move h P)
      refine Cut.Dual.near_of_isTrivial hX hk ?_
      rw [← he, ← he₁, image_image]
      rfl
    have hm : T.move (g.trans k) (T.sum K P) = T.sum K' (T.move h P) := T.move_sum hK P
    have hP : T.move g (T.sum K P) = T.sum K' (T.move h P) := by
      rw [← hm, T.move_trans, T.move_of_isTrivial k hk]
    refine ⟨hP, ?_⟩
    have hl : g.loops = (g.trans k).loops := by
      rw [Diffeo.loops_trans, Diffeo.loops_of_isTrivial hk, MonoidHom.id_comp]
    rw [T.map_eq_of_loops hl hP hm, birth_map hK he₁, hB _ _ _ _ hn]

end BendTheory

namespace SurgeryTheory

variable {C : Type u} [Category.{v} C] {T : SurgeryTheory C} {K L : Cut F}
  {θ : Diffeo K.base L.base} {K' L' : Cut F'} {θ' : Diffeo K'.base L'.base}

/-- The two births at crossed circles are carried along by diffeomorphisms. -/
theorem crossed_map (hB : T.BirthsAgree) (hθ : K.IsCrossed L θ) (hθ' : K'.IsCrossed L' θ')
    {g : Diffeo F F'} {j : Diffeo K.base K'.base} (hK : K.Induces K' g j)
    (hL : g '' L.curve.range = L'.curve.range) {e : L.Dual} (he : e.curve.range = K.curve.range)
    {e' : L'.Dual} (he' : e'.curve.range = K'.curve.range) {Q : T.Pair K.base} {Q' : T.Pair K'.base}
    (hQ : T.move j Q = Q') (l : T.LowerSurgery (T.bend K hθ.dual Q) (T.sum L (T.move θ Q)))
    (l' : T.LowerSurgery (T.bend K' hθ'.dual Q') (T.sum L' (T.move θ' Q'))) {t : T.obj Q ⟶ T.obj Q}
    (ht : (T.bendIso K hθ.dual Q).hom ≫ T.lowerHom l =
      t ≫ (T.map θ rfl).hom ≫ T.birth L e (T.move θ Q)) :
    (T.map j hQ).hom ≫ (T.bendIso K' hθ'.dual Q').hom ≫ T.lowerHom l' =
      t ≫ (T.map j hQ).hom ≫ (T.map θ' rfl).hom ≫ T.birth L' e' (T.move θ' Q') := by
  subst hQ
  obtain ⟨h, hh, hb⟩ := hB.exists_birth_map (K := L) (K' := L') hL (e := e) (e' := e')
    (by rw [he, he', hK.image_curve])
  have hl : (θ.trans h).loops = (j.trans θ').loops := by
    refine MonoidHom.ext fun x => ?_
    obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off hθ.dual finite_empty (notMem_empty _) x
    let p' : Path F'.point F'.point :=
      (p.map g.toDiffeomorph.continuous).cast g.map_point.symm g.map_point.symm
    have hpL : ∀ t, p t ∉ L.curve.range := fun t ht => hp t (.inr ht)
    have hp' : ∀ t, p' t ∉ K'.curve.range ∪ L'.curve.range := fun t ht => by
      rw [← hK.image_curve, ← hL, ← image_union] at ht
      exact hp t (g.toDiffeomorph.injective.mem_set_image.1 ht)
    have hpL' : ∀ t, p' t ∉ L'.curve.range := fun t ht => hp' t (.inr ht)
    rw [Diffeo.loops_trans, Diffeo.loops_trans, MonoidHom.comp_apply, MonoidHom.comp_apply,
      hθ.loops_eq hp hq (q' := L.loop p hpL) fun _ => rfl,
      hh hpL (fun _ => rfl) (q' := L'.loop p' hpL') fun _ => rfl,
      j.loops_eq (p' := K'.loop p' fun t ht => hp' t (.inl ht)) fun t => by
        rw [hq, hK.apply_toFun _ fun ht => hp t (.inl ht)]
        rfl]
    exact (hθ'.loops_eq hp' (fun _ => rfl) fun _ => rfl).symm
  have hm : T.move h (T.move θ Q) = T.move θ' (T.move j Q) := by
    rw [← T.move_trans, ← T.move_trans, T.move_eq_of_loops hl]
  obtain ⟨hP, hb⟩ := hb (T.move θ Q)
  have key : ∀ {R} (hR : T.move h (T.move θ Q) = R)
      (hP' : T.move g (T.sum L (T.move θ Q)) = T.sum L' R),
      T.birth L e _ ≫ (T.map g hP').hom = (T.map h hR).hom ≫ T.birth L' e' R := by
    rintro _ rfl hP'
    exact hb
  have h₁ := congrArg Iso.hom (T.bendIso_map hK (e := hθ.dual) (e' := hθ'.dual) hL (P := Q) rfl
    (T.move_bend hK hL Q))
  have h₂ := T.lowerHom_map g l l' (T.move_bend hK hL Q) (hm ▸ hP)
  have h₃ := key hm (hm ▸ hP)
  rw [Iso.trans_hom, Iso.trans_hom] at h₁
  have h₄ := congrArg Iso.hom (T.map_eq_of_loops hl ((T.move_trans θ h Q).trans hm)
    (T.move_trans j θ' Q))
  rw [← T.map_trans θ h rfl hm, ← T.map_trans j θ' rfl rfl, Iso.trans_hom, Iso.trans_hom] at h₄
  rw [← reassoc_of% h₁, ← h₂, reassoc_of% ht, h₃, reassoc_of% h₄]

/-- The birth on the side of the first handlebody factors through the one on the other side. -/
theorem exists_crossed [Preadditive C] (hB : T.BirthsAgree) (A : LoopAction T)
    (hθ : K.IsCrossed L θ) {P Q : T.Pair K.base} (h : T.UpperSurgery P Q) {e : L.Dual}
    (he : e.curve.range = K.curve.range)
    (l : T.LowerSurgery (T.bend K hθ.dual Q) (T.sum L (T.move θ Q))) :
    ∃ t : T.obj Q ⟶ T.obj Q, (T.bendIso K hθ.dual Q).hom ≫ T.lowerHom l =
      t ≫ (T.map θ rfl).hom ≫ T.birth L e (T.move θ Q) := by
  have hQ : T.move θ.symm (T.move θ Q) = Q := by
    rw [← T.move_trans, Diffeo.self_trans_symm,
      T.move_of_isTrivial _ (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl)]
  have l₀ : T.LowerSurgery (T.sum K Q) (T.bend L hθ.symm.dual (T.move θ Q)) := by
    have := T.lowerSurgery_symm (T.lowerSurgery_crossed hθ.symm (T.upperSurgery_move θ h))
    rwa [hQ] at this
  have h₁ := T.upperSurgery_neck hθ.dual h
  obtain ⟨s, -, hs, -⟩ := (A.isNeck K hθ.dual h₁ (T.upperSurgery_symm h₁)).exists_section
  have hr := T.lowerHom_right hθ hθ.symm.dual l₀ h₁ l
  refine ⟨(T.bendIso K hθ.dual Q).hom ≫ s ≫ T.lowerHom l₀ ≫
    (T.bendIso L hθ.symm.dual (T.move θ Q)).inv ≫ (T.map θ rfl).inv, ?_⟩
  obtain ⟨-, -, -, -, -, hX, -⟩ := T.exists_system (T.move θ Q)
  rw [hB L e hθ.symm.dual _ (Cut.Dual.near_of_isTrivial hX (k := .refl F) (.id _) ?_)]
  · simp only [Category.assoc, Iso.inv_hom_id_assoc, BendTheory.birth]
    rw [hr, reassoc_of% hs]
  · exact (image_id _).trans he

/-- **Births on either side** differ by a natural endomorphism. -/
theorem exists_comparesBirths [Preadditive C] (hB : T.BirthsAgree) (A : LoopAction T) :
    ∃ τ : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ⟶ T.obj P, T.ComparesBirths τ := by
  have key : ∀ {F₀ : BasedSurface} (P : T.Pair F₀), ∃ t : T.obj P ⟶ T.obj P,
      ∀ {P' : T.Pair F₀} (_ : T.UpperSurgery P' P) {F : BasedSurface} {K L : Cut F}
        {θ : Diffeo K.base L.base} (hθ : K.IsCrossed L θ) (j : Diffeo F₀ K.base) {Q : T.Pair K.base}
        (hQ : T.move j P = Q) {e : L.Dual} (_ : e.curve.range = K.curve.range)
        (l : T.LowerSurgery (T.bend K hθ.dual Q) (T.sum L (T.move θ Q))),
        (T.map j hQ).hom ≫ (T.bendIso K hθ.dual Q).hom ≫ T.lowerHom l =
          t ≫ (T.map j hQ).hom ≫ (T.map θ rfl).hom ≫ T.birth L e (T.move θ Q) := by
    intro F₀ P
    by_cases hP : ∃ P', T.UpperSurgery P' P
    swap
    · exact ⟨𝟙 _, fun h => (hP ⟨_, h⟩).elim⟩
    obtain ⟨P', hP⟩ := hP
    obtain ⟨F₂, K₀, e₀, j₀, -⟩ := exists_smallHandle F₀ isOpen_univ ⟨F₀.point, trivial⟩
    obtain ⟨L₀, c₀, hL₀, hc₀⟩ := e₀.exists_cut
    obtain ⟨θ₀, hθ₀⟩ := Cut.exists_isCrossed K₀ L₀ (hL₀ ▸ e₀.isTransverse) (hL₀ ▸ e₀.crossing)
    have h₀ := T.upperSurgery_move j₀.symm hP
    obtain ⟨t₀, ht₀⟩ := exists_crossed hB A hθ₀ h₀ (congrArg SimpleClosedCurve.range hc₀)
      (T.lowerSurgery_crossed hθ₀ h₀)
    refine ⟨(T.map j₀.symm rfl).hom ≫ t₀ ≫ (T.map j₀.symm rfl).inv, ?_⟩
    intro _ _ F K L θ hθ j Q hQ e he l
    obtain ⟨g, f, hK, hg, hf⟩ := Cut.exists_induces_isotopic e₀ hθ.dual (j₀.trans j) isOpen_univ
      isPreconnected_univ (subset_univ _) (subset_univ _)
    have hl : (j₀.symm.trans ((j₀.trans j).trans f)).loops = j.loops := by
      rw [Diffeo.loops_trans, Diffeo.loops_trans, Diffeo.loops_trans, Diffeo.loops_of_isTrivial
        (Diffeo.isTrivial_of_isIsotopicToIdIn hf fun h => h.2 rfl), MonoidHom.id_comp,
        MonoidHom.comp_assoc, Diffeo.loops_comp_symm, MonoidHom.comp_id]
    have hQ₀ : T.move ((j₀.trans j).trans f) (T.move j₀.symm P) = Q := by
      rw [← T.move_trans, T.move_eq_of_loops hl, hQ]
    have h₁ := crossed_map hB hθ₀ hθ hK (hL₀ ▸ hg) (congrArg SimpleClosedCurve.range hc₀) he hQ₀
      _ l ht₀
    have h₂ := congrArg Iso.hom (T.map_eq_of_loops hl ((T.move_trans _ _ _).trans hQ₀) hQ)
    rw [← T.map_trans j₀.symm _ rfl hQ₀, Iso.trans_hom] at h₂
    rw [← h₂, Category.assoc, h₁]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  choose τ hτ using @key
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro F₀ F₁ g P Q _ h hQ
    subst hQ
    obtain ⟨F, K, e₀, j, -⟩ := exists_smallHandle F₁ isOpen_univ ⟨F₁.point, trivial⟩
    obtain ⟨L, c, hL, hc⟩ := e₀.exists_cut
    obtain ⟨θ, hθ⟩ := Cut.exists_isCrossed K L (hL ▸ e₀.isTransverse) (hL ▸ e₀.crossing)
    have h' := T.upperSurgery_move g h
    have l := T.lowerSurgery_crossed hθ (T.upperSurgery_move j.symm h')
    have h₁ := hτ Q h hθ (g.trans j.symm) (T.move_trans g j.symm Q)
      (congrArg SimpleClosedCurve.range hc) l
    have h₂ := hτ _ h' hθ j.symm rfl (congrArg SimpleClosedCurve.range hc) l
    rw [← T.map_trans g j.symm rfl rfl, Iso.trans_hom, Category.assoc, h₂] at h₁
    rw [← cancel_mono ((T.map j.symm rfl).hom ≫ (T.map θ rfl).hom ≫ T.birth L c _)]
    simpa only [Category.assoc] using h₁.symm
  · intro F₀ P Q h
    obtain ⟨F, K, e₀, j, -⟩ := exists_smallHandle F₀ isOpen_univ ⟨F₀.point, trivial⟩
    obtain ⟨L, c, hL, hc⟩ := e₀.exists_cut
    obtain ⟨θ, hθ⟩ := Cut.exists_isCrossed K L (hL ▸ e₀.isTransverse) (hL ▸ e₀.crossing)
    have h' := T.upperSurgery_move j.symm h
    have lP := T.lowerSurgery_crossed hθ (T.upperSurgery_symm h')
    have lQ := T.lowerSurgery_crossed hθ h'
    have hP := hτ P (T.upperSurgery_symm h) hθ j.symm rfl (congrArg SimpleClosedCurve.range hc) lP
    have hQ := hτ Q h hθ j.symm rfl (congrArg SimpleClosedCurve.range hc) lQ
    have e₁ := T.upperHom_map j.symm h h' rfl rfl
    have e₂ := T.upperHom_map θ h' (T.upperSurgery_move θ h') rfl rfl
    have e₃ := T.birth_upperHom L c (T.upperSurgery_move θ h')
    have e₄ := T.bendIso_upperHom K hθ.dual h'
    have e₅ := T.lowerHom_upperHom hθ h' lP lQ
    rw [← cancel_mono ((T.map j.symm rfl).hom ≫ (T.map θ rfl).hom ≫ T.birth L c _),
      Category.assoc, Category.assoc, ← hQ, reassoc_of% e₁, reassoc_of% e₁, reassoc_of% e₂, ← e₃]
    have h₁ := reassoc_of% hP
    exact (h₁ _).symm.trans (by rw [e₅, reassoc_of% e₄])
  · intro F K L θ hθ e he P Q h l
    have hr := Diffeo.isTrivial_of_apply_eq (Diffeo.refl K.base) fun _ => rfl
    have h₁ := hτ Q h hθ (.refl K.base) (T.move_of_isTrivial _ hr Q) he l
    rwa [T.map_of_isTrivial _ hr, Iso.refl_hom, Category.id_comp, Category.id_comp] at h₁

end SurgeryTheory

end FurtherProofs.FloerNaturality

end
