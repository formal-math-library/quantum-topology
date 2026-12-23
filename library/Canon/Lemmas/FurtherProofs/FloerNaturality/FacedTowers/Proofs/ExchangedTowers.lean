/-
Towers along circles of which one is exchanged for a dual one.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.AlongSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.NearBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.CrossedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.FacedTowers.Proofs.LowerBodies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodyPairSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ComparedBirths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.CrossedBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryModel

/-!
# Towers along exchanged circles

Two systems of circles on a surface differ in one circle, which is exchanged for a dual one, and all
circles have dual ones in a handlebody. Surgery on the one system and on the other gives the same
surface, with two pairs of handlebodies that are joined by a surgery on the second one. Then the
bends of a tower along the first system, followed by a surgery on the first handlebody, are the
surgery on the second handlebody, followed by the bends of a tower along the second system, up to
the endomorphism that compares births.

Route: the exchanged circle comes first in both towers, and the others are added in the same way.

## Main results

* `FurtherProofs.FloerNaturality.SurgeryTheory.ComparesBirths.bendIso_lowerHom_of_disjoint`: the
  exchanged circle;
* `FurtherProofs.FloerNaturality.SurgeryTheory.ComparesBirths.exists_towers`: all circles.
-/

noncomputable section

open CategoryTheory Set Canon FloerAnalysis
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F₀ F : BasedSurface} {C : Type u} [Category.{v} C] {M : ModelTheory bodyPairs C}
  {N : SurgeryModel bodySurgeries M}
  {τ : ∀ {F : BasedSurface} (P : N.toSurgeryTheory.Pair F),
    N.toSurgeryTheory.obj P ⟶ N.toSurgeryTheory.obj P}

/-- **Surgeries at crossed circles** with dual circles in one handlebody. -/
theorem SurgeryTheory.ComparesBirths.bendIso_lowerHom_of_disjoint
    (hτ : N.toSurgeryTheory.ComparesBirths τ) (hB : M.toBendTheory.BirthsAgree) {K L : Cut F}
    {θ : Diffeo K.base L.base} (hθ : K.IsCrossed L θ) {P Q : BodyPair K.base}
    (h : P.IsUpperSurgery Q) {e : K.Dual} {p : L.Dual}
    (he : Disjoint e.curve.range L.curve.range) (hp : Disjoint p.curve.range K.curve.range)
    {Q' : BodyPair L.base} (hQ : Q.move θ = Q') (l : (P.bend K e).IsLowerSurgery (Q'.bend L p)) :
    (N.toSurgeryTheory.bendIso K e P).hom ≫ N.toSurgeryTheory.lowerHom l =
      N.toSurgeryTheory.upperHom h ≫ τ Q ≫ (N.toSurgeryTheory.map θ hQ).hom ≫
        (N.toSurgeryTheory.bendIso L p Q').hom := by
  subst hQ
  have hU : L.addDual p (Q.upper.map θ.loops) = K.addDual e P.upper := l.upper_eq
  have h1 : e.Near Q.upper hθ.dual := by
    refine hθ.near (d := p) Q.normal_upper he ?_
    rw [hU]
    exact Cut.bounds_add (some e) P.upper
  have h2 : p.Near (P.upper.map θ.loops) hθ.symm.dual := by
    refine hθ.symm.near (d := e) (P.normal_upper.map _ θ.loops_surjective) hp ?_
    rw [Subgroup.map_map, θ.loops_symm_comp, Subgroup.map_id, ← hU]
    exact Cut.bounds_add (some p) _
  exact hτ.bendIso_lowerHom_of_isCrossed hB hθ h (d := hθ.symm.dual) rfl
    (bodyPairs.bend_eq_of_near he h1) h1 h2.symm l

/-- A circle has more than one point. -/
theorem exists_apply_ne_of_curve (γ : SimpleClosedCurve (𝓡 2) F) (x : F) : ∃ t, γ t ≠ x := by
  by_contra! h
  obtain ⟨m, hm⟩ := γ.injective_mod 0 (1 / 2) ((h 0).trans (h (1 / 2)).symm)
  have h2 : 2 * m = 1 := by
    have h3 : (2 * m : ℝ) = 1 := by linarith
    exact_mod_cast h3
  omega

/-- A circle that crosses a circle of a system once does not belong to the system. -/
theorem BasedSurface.IsCircleSystem.range_notMem {c : Set (Set F)}
    {γ γ' : SimpleClosedCurve (𝓡 2) F} (hc : F.IsCircleSystem (insert γ'.range c))
    (hx : ∃ x, γ.range ∩ γ'.range = {x}) : γ.range ∉ c := fun h => by
  obtain ⟨x, hx⟩ := hx
  have h1 : γ.range = γ'.range := by
    by_contra h1
    exact disjoint_left.1 (hc.disjoint (.inr h) (.inl rfl) h1) (hx.ge rfl).1 (hx.ge rfl).2
  rw [h1, inter_self] at hx
  obtain ⟨t, ht⟩ := exists_apply_ne_of_curve γ' x
  exact ht (hx.le ⟨t, rfl⟩)

namespace Cut

variable {K : Cut F} {c : Set (Set F)}

/-- One more circle after surgery. -/
theorem after_insert {S : Set F} (h : S ≠ K.curve.range) :
    K.after (insert S c) = insert (K.cap.toFun '' S) (K.after c) := by
  rw [after, insert_sdiff_of_notMem _ (by simpa using h), image_insert_eq]
  rfl

/-- Surgery takes one circle away. -/
theorem ncard_after (hc : F.IsCircleSystem c) (hK : K.curve.range ∈ c) :
    (K.after c).ncard + 1 = c.ncard := by
  have h1 : (K.after c).ncard = (c \ {K.curve.range}).ncard :=
    InjOn.ncard_image fun S hS S' hS' h => (K.cap.leftInvOn.injOn.image_eq_image_iff
      (hc.subset_compl hK hS) (hc.subset_compl hK hS')).1 h
  rw [h1, ncard_sdiff_singleton_add_one hK hc.finite]

end Cut

/-- A surgery on the first handlebody after a bend was one before it. -/
theorem BodyPair.IsLowerSurgery.of_bend {K : Cut F} {e : K.Dual} {P Q : BodyPair K.base}
    (h : (P.bend K e).IsLowerSurgery (Q.bend K e)) (hP : P.IsTorsion) (hQ : Q.IsTorsion)
    (hu : Q.upper = P.upper) (hs : ∃ (g : ℕ) (b b' : Fin g → SimpleClosedCurve (𝓡 2) K.base),
      IsExchangeSystem (⊤ : Body K.base) P.lower Q.lower b b') : P.IsLowerSurgery Q where
  upper_eq := hu
  left := hP
  right := hQ
  isSurgery :=
    { exists_system := hs
      exists_relation := fun L hL L' hL' hV => by
        obtain ⟨R, hR⟩ := Cut.exists_isWinding e hL
        obtain ⟨R', hR'⟩ := Cut.exists_isWinding e hL'
        obtain ⟨k, hk, N, ⟨hN, hN'⟩, hkN⟩ := h.isSurgery.exists_relation R
          (Cut.mem_windings_addCut.2 ⟨L, hL, hR.mono subset_union_left⟩) R'
          (Cut.mem_windings_addCut.2 ⟨L', hL', hR'.mono subset_union_left⟩)
          ((hR.add hR').mem_addDual hV)
        obtain ⟨M, hM, h1⟩ := Cut.mem_windings_addCut.1 hN
        obtain ⟨M', hM', h1'⟩ := Cut.mem_windings_addCut.1 hN'
        obtain rfl := h1.unique h1' subset_rfl subset_rfl
        exact ⟨k, hk, M, ⟨hM, hM'⟩,
          ((((hR.mono subset_union_left).smul K.notMem k).add h1).of_mem_addDual hkN).1⟩ }

/-- The circles of a pair of handlebodies are a positive number. -/
theorem BodyPair.exists_isOfType (P : BodyPair F) : ∃ g, 0 < g ∧ Surface.IsOfType F g 0 0 :=
  let ⟨g, _, h⟩ := P.exists_lower
  ⟨g, h.pos, h.isOfType⟩

/-- Surgeries at crossed circles after diffeomorphisms. -/
theorem SurgeryTheory.ComparesBirths.towerBend_lowerHom {T : SurgeryTheory C}
    {τ : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ⟶ T.obj P} (hτ : T.ComparesBirths τ)
    {K L : Cut F} {θ : Diffeo K.base L.base} {g : Diffeo F₀ K.base} {g' : Diffeo F₀ L.base}
    (hl : (g.trans θ).loops = g'.loops) {P Q : T.Pair F₀} (h : T.UpperSurgery P Q)
    (hm : T.move θ (T.move g Q) = T.move g' Q) {e : K.Dual} {p : L.Dual}
    {l : T.LowerSurgery (T.bend K e (T.move g P)) (T.bend L p (T.move g' Q))}
    (hK : (T.bendIso K e (T.move g P)).hom ≫ T.lowerHom l = T.upperHom (T.upperSurgery_move g h) ≫
      τ (T.move g Q) ≫ (T.map θ hm).hom ≫ (T.bendIso L p (T.move g' Q)).hom) :
    (T.towerBend (.handle K e (.move g .refl)) P).hom ≫ T.lowerHom l =
      T.upperHom h ≫ τ Q ≫ (T.towerBend (.handle L p (.move g' .refl)) Q).hom := by
  have h₁ := T.map_trans g θ rfl hm ((T.move_trans g θ Q).trans hm)
  rw [T.map_eq_of_loops hl ((T.move_trans g θ Q).trans hm) rfl] at h₁
  have h₂ : (T.map g rfl).hom ≫ (T.bendIso K e (T.move g P)).hom ≫ T.lowerHom l =
      T.upperHom h ≫ τ Q ≫ (T.map g' rfl).hom ≫ (T.bendIso L p (T.move g' Q)).hom := by
    rw [hK, ← reassoc_of% T.upperHom_map g h _ rfl rfl, ← reassoc_of% hτ.comp_map g h rfl, ← h₁,
      Iso.trans_hom, Category.assoc]
  exact (eq_whisker (eq_whisker (Category.id_comp _) _) _).trans ((Category.assoc _ _ _).trans
    (h₂.trans (whisker_eq _ (whisker_eq _ (eq_whisker (Category.id_comp _) _).symm))))

/-- Homomorphisms after surgery at crossed circles. -/
theorem Cut.IsCrossed.comp_loops {K L : Cut F} {θ : Diffeo K.base L.base} (hθ : K.IsCrossed L θ)
    {A : Type*} [Group A] {σ : FundamentalGroup F F.point →* A}
    {β : FundamentalGroup K.base K.base.point →* A} {β' : FundamentalGroup L.base L.base.point →* A}
    (hβ : K.Lifts β σ) (hβ' : L.Lifts β' σ) : β'.comp θ.loops = β := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨p, q, hp, hq, -, rfl⟩ := K.exists_loop_off hθ.dual finite_empty (notMem_empty _) x
  have hp' : ∀ t, p t ∉ L.curve.range := fun t ht => hp t (.inr ht)
  rw [MonoidHom.comp_apply, hθ.loops_eq hp hq (q' := L.loop p hp') fun _ => rfl,
    ← hβ'.apply_eq p _ hp' fun _ => rfl]
  exact hβ.apply_eq p q (fun t ht => hp t (.inl ht)) hq

/-- Arrows along no circle. -/
theorem BendTheory.Arrow.IsAlong.exists_move {G H : Type*} [Group G] [Group H]
    {ι : FundamentalGroup F₀ F₀.point →* G} {κ : G →* H} {P : BodyPair F₀}
    (hP : P.upper = (κ.comp ι).ker) {ρ : FundamentalGroup F F.point →* G} {c : Set (Set F)}
    {x : M.toBendTheory.Arrow P F}
    (hx : BendTheory.Arrow.IsAlong (T := M.toBendTheory) ι κ P ρ c x) (hc : c = ∅) {U : Body F}
    (hU : ∃ (g : ℕ) (u : Fin g → SimpleClosedCurve (𝓡 2) F), U.IsCompleteSystem u)
    (hρ : U ≤ (κ.comp ρ).ker) :
    ∃ g : Diffeo F₀ F, ρ.comp g.loops = ι ∧ P.upper.map g.loops = U := by
  cases hx with
  | move g h => exact ⟨g, h, BodyPair.map_upper_eq hP h hU hρ⟩
  | handle K e hK _ _ _ => exact absurd hK (hc ▸ notMem_empty _)

section Towers

variable {P Q : BodyPair F₀} {G G' H H' : Type*} [Group G] [Group G'] [Group H] [Group H']
  {ι : FundamentalGroup F₀ F₀.point →* G} {ι' : FundamentalGroup F₀ F₀.point →* G'} {κ : G →* H}
  {κ' : G' →* H'} {α : G →* FundamentalGroup F₀ F₀.point} {α' : G' →* FundamentalGroup F₀ F₀.point}

/-- **Towers along exchanged circles.** -/
theorem SurgeryTheory.ComparesBirths.exists_towers (hτ : N.toSurgeryTheory.ComparesBirths τ)
    (hT : M.toBendTheory.Commutes) (hB : M.toBendTheory.BirthsAgree) (h : P.IsUpperSurgery Q)
    (hP : P.upper = (κ.comp ι).ker) (hQ : Q.upper = (κ'.comp ι').ker)
    (hα : α.comp ι = MonoidHom.id _) (hα' : α'.comp ι' = MonoidHom.id _) {n : ℕ} {c : Set (Set F)}
    (hn : c.ncard = n) {γ γ' : SimpleClosedCurve (𝓡 2) F} (ht : γ.IsTransverse γ')
    (hγ : ∃ x, γ.range ∩ γ'.range = {x}) (hc : F.IsCircleSystem (insert γ.range c))
    (hc' : F.IsCircleSystem (insert γ'.range c)) {ρ : FundamentalGroup F F.point →* G}
    {ρ' : FundamentalGroup F F.point →* G'} (hρ : α.comp ρ = α'.comp ρ')
    {x : M.toBendTheory.Arrow P F} {x' : M.toBendTheory.Arrow Q F}
    (hx : BendTheory.Arrow.IsAlong (T := M.toBendTheory) ι κ P ρ (insert γ.range c) x)
    (hx' : BendTheory.Arrow.IsAlong (T := M.toBendTheory) ι' κ' Q ρ' (insert γ'.range c) x')
    {U : Body F} (hU : ∃ (g : ℕ) (u : Fin g → SimpleClosedCurve (𝓡 2) F), U.IsCompleteSystem u)
    (hd : U.HasDuals (insert γ.range (insert γ'.range c))) (hUρ : U ≤ (κ.comp ρ).ker)
    (hUρ' : U ≤ (κ'.comp ρ').ker) :
    ∃ t t' : Tower F₀ F, t.IsAlong ι P.upper ρ U (insert γ.range c) ∧
      t'.IsAlong ι' Q.upper ρ' U (insert γ'.range c) ∧
      (∃ (g : ℕ) (b b' : Fin g → SimpleClosedCurve (𝓡 2) F), IsExchangeSystem (⊤ : Body F)
        (BodyPair.lower (M.toBendTheory.towerPair t P))
        (BodyPair.lower (M.toBendTheory.towerPair t' Q)) b b') ∧
      ∀ l : BodyPair.IsLowerSurgery (M.toBendTheory.towerPair t P) (M.toBendTheory.towerPair t' Q),
        (M.toBendTheory.towerBend t P).hom ≫ N.toSurgeryTheory.lowerHom l =
          N.toSurgeryTheory.upperHom h ≫ τ Q ≫ (M.toBendTheory.towerBend t' Q).hom := by
  have hγ' : ∃ x, γ'.range ∩ γ.range = {x} := inter_comm _ _ ▸ hγ
  induction n generalizing F with
  | zero =>
    obtain rfl : c = ∅ := (ncard_eq_zero (hc.finite.subset (subset_insert _ _))).1 hn
    have hempty : ∀ {K : Cut F} {δ : SimpleClosedCurve (𝓡 2) F}, K.curve.range = δ.range →
        K.after (insert δ.range ∅) = ∅ := fun h => by simp [Cut.after, h]
    obtain ⟨K, hK⟩ := hc.exists_cut (.inl rfl)
    obtain ⟨L, hL⟩ := hc'.exists_cut (.inl rfl)
    obtain ⟨θ, hθ⟩ := K.exists_isCrossed L (ht.of_range_eq hK hL) (by rwa [hK, hL])
    have hne : γ.range ≠ γ'.range := (BasedSurface.IsCircleSystem.range_notMem
      (c := {γ'.range}) (by simpa using hc') hγ ·)
    obtain ⟨ρ₀, hρ₀⟩ := K.exists_lifts (hx.bounds hc (.inl hK))
    obtain ⟨ρ₀', hρ₀'⟩ := L.exists_lifts (hx'.bounds hc' (.inl hL))
    obtain ⟨_, y, -, hy, -⟩ := hx.exists_handle hT hB hP hc (.inl hK) hρ₀
    obtain ⟨_, y', -, hy', -⟩ := hx'.exists_handle hT hB hQ hc' (.inl hL) hρ₀'
    obtain ⟨e, he, he'⟩ := hd.exists_dual (K := K) (.inl hK)
    obtain ⟨p, hp, hp'⟩ := hd.exists_dual (K := L) (.inr (.inl hL))
    obtain ⟨V₀, hV₀, hV⟩ := p.exists_addDual hU hp (BodyPair.exists_isOfType y'.pair)
    obtain ⟨U₀, hU₀, rfl⟩ := e.exists_addDual hU he (BodyPair.exists_isOfType y.pair)
    obtain ⟨g, hg, rfl⟩ := hy.exists_move hP (hempty hK) hU₀ ((hρ₀.comp κ).le_ker (b := some e) hUρ)
    obtain ⟨g', hg', rfl⟩ := hy'.exists_move hQ (hempty hL) hV₀
      ((hρ₀'.comp κ').le_ker (b := some p) (hV.trans_le hUρ'))
    have hl : (g.trans θ).loops = g'.loops := by
      have h₁ := hθ.comp_loops (hρ₀.comp α) (hρ ▸ hρ₀'.comp α')
      have h₂ : (α'.comp ρ₀').comp g'.loops = MonoidHom.id _ := (congrArg α'.comp hg').trans hα'
      have h₃ : (α'.comp ρ₀').comp (g.trans θ).loops = MonoidHom.id _ := by
        rw [Diffeo.loops_trans, ← MonoidHom.comp_assoc, h₁]
        exact (congrArg α.comp hg).trans hα
      refine MonoidHom.ext fun x => ?_
      obtain ⟨z, hz⟩ := g'.loops_surjective ((g.trans θ).loops x)
      have h₄ := DFunLike.congr_fun h₂ z
      rw [MonoidHom.comp_apply, hz] at h₄
      exact hz.symm.trans (congrArg g'.loops (h₄.symm.trans (DFunLike.congr_fun h₃ x)))
    have hm : (Q.move g).move θ = Q.move g' :=
      (bodyPairs.move_trans g θ Q).symm.trans (bodyPairs.move_eq_of_loops hl Q)
    refine ⟨.handle K e (.move g .refl), .handle L p (.move g' .refl),
      .handle K e (.inl hK) hρ₀ (hempty hK ▸ .move g hg),
      hV ▸ .handle L p (.inl hL) hρ₀' (hempty hL ▸ .move g' hg'), ?_, fun l => ?_⟩
    · have h₁ : L.addCut (Q.move g').lower = K.addDual hθ.dual (P.move g).lower := by
        rw [← hm]
        exact (hθ.addCut_map _).trans (congrArg _ (h.move g).lower_eq)
      obtain ⟨n, b, b', hb⟩ :=
        (isSurgery_dual hθ.dual (X := ⊤) (P.move g).exists_lower).exists_system
      rw [← h₁] at hb
      exact ⟨n, b, b', hb⟩
    · exact hτ.towerBend_lowerHom hl h hm (hτ.bendIso_lowerHom_of_disjoint hB hθ (h.move g)
        (hL ▸ he' _ (.inr (.inl rfl)) (hK ▸ hne.symm)) (hK ▸ hp' _ (.inl rfl) (hL ▸ hne)) hm l)
  | succ n ih =>
    obtain ⟨S, hS⟩ : c.Nonempty := nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨K, rfl⟩ := hc.exists_cut (.inr hS)
    have hγK : γ.range ≠ K.curve.range := fun h => hc'.range_notMem hγ (h ▸ hS)
    have hγK' : γ'.range ≠ K.curve.range := fun h => hc.range_notMem hγ' (h ▸ hS)
    have hd₁ := hc.disjoint (.inl rfl) (.inr hS) hγK
    have hd₁' := hc'.disjoint (.inl rfl) (.inr hS) hγK'
    obtain ⟨γ₀, hγt, hγr⟩ := K.exists_curve hd₁
    obtain ⟨γ₀', hγt', hγr'⟩ := K.exists_curve hd₁'
    obtain ⟨e, he, -⟩ := hd.exists_dual (K := K) (.inr (.inr hS))
    obtain ⟨ρ₀, hρ₀⟩ := K.exists_lifts (hx.bounds hc (.inr hS))
    obtain ⟨ρ₀', hρ₀'⟩ := K.exists_lifts (hx'.bounds hc' (.inr hS))
    obtain ⟨_, y, -, hy, -⟩ := hx.exists_handle hT hB hP hc (.inr hS) hρ₀
    obtain ⟨_, y', -, hy', -⟩ := hx'.exists_handle hT hB hQ hc' (.inr hS) hρ₀'
    obtain ⟨U₀, hU₀, rfl⟩ := e.exists_addDual hU he (BodyPair.exists_isOfType y.pair)
    have hn₀ : U₀.Normal := let ⟨_, _, h⟩ := hU₀; h.isOfSystem.2.2.2.1
    have e₁ : K.after (insert γ.range c) = insert γ₀.range (K.after c) :=
      (Cut.after_insert hγK).trans (congrArg (insert · _) hγr.symm)
    have e₂ : K.after (insert γ'.range c) = insert γ₀'.range (K.after c) :=
      (Cut.after_insert hγK').trans (congrArg (insert · _) hγr'.symm)
    have hcross : ∃ x, γ₀.range ∩ γ₀'.range = {x} := by
      obtain ⟨x, hx⟩ := hγ
      rw [hγr, hγr']
      exact ⟨K.cap.toFun x, (K.cap.leftInvOn.injOn.image_inter (disjoint_left.1 hd₁)
        (disjoint_left.1 hd₁')).symm.trans ((congrArg _ hx).trans image_singleton)⟩
    have hd₀ := hd.after hn₀ (.inr (.inr hS)) fun S' hS' hne => by
      rcases hS' with rfl | rfl | hS'
      exacts [hd₁, hd₁', hc.disjoint (.inr hS') (.inr hS) hne]
    rw [Cut.after_insert hγK, Cut.after_insert hγK', ← hγr, ← hγr'] at hd₀
    obtain ⟨t, t', h₁, h₂, ⟨g, b, b', hb⟩, h₃⟩ := ih (c := K.after c)
      (by have := Cut.ncard_after (hc.mono (subset_insert _ _)) hS; omega)
      (SimpleClosedCurve.CutAndCap.isTransverse_toFun ht (disjoint_left.1 hd₁)
        (disjoint_left.1 hd₁') hγt hγt') hcross (e₁ ▸ hc.after (.inr hS)) (e₂ ▸ hc'.after (.inr hS))
      ((hρ₀.comp α).unique (hρ ▸ hρ₀'.comp α')) (e₁ ▸ hy) (e₂ ▸ hy') hU₀ hd₀
      ((hρ₀.comp κ).le_ker (b := some e) hUρ) ((hρ₀'.comp κ').le_ker (b := some e) hUρ')
      (inter_comm _ _ ▸ hcross)
    refine ⟨.handle K e t, .handle K e t', .handle K e (.inr hS) hρ₀ (e₁ ▸ h₁),
      .handle K e (.inr hS) hρ₀' (e₂ ▸ h₂), ?_, fun l => ?_⟩
    · obtain ⟨c, c', hc⟩ := (hb.exists_handle inferInstance e).1
      exact ⟨_, c, c', hc.mono le_top⟩
    · have l₀ := BodyPair.IsLowerSurgery.of_bend l (h.left.towerPair M t) (h.right.towerPair M t')
        ((h₂.upper_towerPair M rfl).trans (h₁.upper_towerPair M rfl).symm) ⟨g, b, b', hb⟩
      have h₄ := N.toSurgeryTheory.bendIso_lowerHom K e l₀
      exact (Category.assoc _ _ _).trans ((whisker_eq _ h₄).trans ((Category.assoc _ _ _).symm.trans
        ((eq_whisker (h₃ l₀) _).trans ((Category.assoc _ _ _).trans (whisker_eq _
          (Category.assoc _ _ _))))))

end Towers

end FurtherProofs.FloerNaturality

end
