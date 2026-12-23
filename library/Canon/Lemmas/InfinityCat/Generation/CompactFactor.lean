import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.HomSpaceNerveWeak

/-!
# Maps out of compact objects into filtered colimits

A map from a `κ`-compact object to the colimit of a small `κ`-filtered diagram factors in the
homotopy category through one of the values.  The weak equivalence in the definition of compact
objects is tested against a discrete simplicial set: on the arrows from the object to the cocone,
the property of factoring is constant along edges and holds over the diagram.

## Main results

* `SSet.homMk_square`: the two ways around a square agree in the homotopy category.
* `InfinityCat.IsColimitCocone.exists_factor_of_isCardinalCompact`: the factorisation.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace SSet

variable {C : SSet.{u}}

/-- In a square the diagonal is the composite along either of the two ways around. -/
theorem homMk_square (φ : Δ[1] ⊗ Δ[1] ⟶ C) {a b c d : C _⦋0⦌} (top : Edge a b) (right : Edge b d)
    (left : Edge a c) (bot : Edge c d) (D : Edge a d)
    (htop : top.edge = yonedaEquiv (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ φ))
    (hright : right.edge = yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ φ))
    (hleft : left.edge = yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ φ))
    (hbot : bot.edge = yonedaEquiv (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ φ))
    (hD : D.edge = yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ φ)) :
    Truncated.HomotopyCategory.homMk top.toTruncated ≫
        Truncated.HomotopyCategory.homMk right.toTruncated =
      Truncated.HomotopyCategory.homMk D.toTruncated ∧
    Truncated.HomotopyCategory.homMk left.toTruncated ≫
        Truncated.HomotopyCategory.homMk bot.toTruncated =
      Truncated.HomotopyCategory.homMk D.toTruncated := by
  have e : ∀ (i : Fin 3) (α β : Δ[2] ⟶ (Δ[1] : SSet.{u})) (α' β' : Δ[1] ⟶ (Δ[1] : SSet.{u})),
      stdSimplex.δ i ≫ α = α' → stdSimplex.δ i ≫ β = β' →
      C.δ i (yonedaEquiv (lift α β ≫ φ)) = yonedaEquiv (lift α' β' ≫ φ) := by
    intro i α β α' β' hα hβ
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, hα, hβ]
  have hδ : ∀ (i : Fin 3) (j : Fin 2) (v : Fin 2), (∀ r, j.predAbove (i.succAbove r) = v) →
      stdSimplex.δ i ≫ stdSimplex.σ j = (const (stdSimplex.obj₀Equiv.symm v) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]) := fun i j v hr => by
    ext m t
    exact stdSimplex.ext _ _ fun l => hr _
  have hid : ∀ (i : Fin 3) (j : Fin 2), (∀ r, j.predAbove (i.succAbove r) = r) →
      stdSimplex.δ i ≫ stdSimplex.σ j = 𝟙 (Δ[1] : SSet.{u}) := fun i j hr => by
    ext m t
    exact stdSimplex.ext _ _ fun l => hr _
  refine ⟨Truncated.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := top)
      (e₁₂ := right) (e₀₂ := D)
      (yonedaEquiv (lift (stdSimplex.σ 1) (stdSimplex.σ 0) ≫ φ)) ?_ ?_ ?_).toTruncated,
    Truncated.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (e₀₁ := left)
      (e₁₂ := bot) (e₀₂ := D)
      (yonedaEquiv (lift (stdSimplex.σ 0) (stdSimplex.σ 1) ≫ φ)) ?_ ?_ ?_).toTruncated⟩
  · rw [htop]; exact e 2 _ _ _ _ (hid 2 1 (by decide)) (hδ 2 0 0 (by decide))
  · rw [hright]; exact e 0 _ _ _ _ (hδ 0 1 1 (by decide)) (hid 0 0 (by decide))
  · rw [hD]; exact e 1 _ _ _ _ (hid 1 1 (by decide)) (hid 1 0 (by decide))
  · rw [hleft]; exact e 2 _ _ _ _ (hδ 2 0 0 (by decide)) (hid 2 1 (by decide))
  · rw [hbot]; exact e 0 _ _ _ _ (hid 0 0 (by decide)) (hδ 0 1 1 (by decide))
  · rw [hD]; exact e 1 _ _ _ _ (hid 1 0 (by decide)) (hid 1 1 (by decide))

variable {F : SSet.{u}} {x : C _⦋0⦌} {q : F ⟶ C}

/-- A map out of the point is the constant at its value. -/
theorem yonedaEquiv_symm_eq_const {X : SSet.{u}} (z : X _⦋0⦌) : yonedaEquiv.symm z = const z :=
  yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (yonedaEquiv_const z).symm)

/-- The unique map to the point is constant. -/
theorem from_eq_const (T : SSet.{u}) :
    stdSimplex.isTerminalObj₀.from T = const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The arrow of a vertex of the comma object under an object. -/
noncomputable def commaArrowEdge (e : (comma (const (X := Δ[0]) x) q) _⦋0⦌) : C _⦋1⦌ :=
  yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from Δ[1]) (𝟙 _) ≫
    commaCylinder (yonedaEquiv.symm e))

/-- The arrow of a vertex starts at the object. -/
theorem δ_one_commaArrowEdge (e : (comma (const (X := Δ[0]) x) q) _⦋0⦌) :
    C.δ 1 (commaArrowEdge e) = x := by
  rw [commaArrowEdge, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc,
    comp_lift, Category.comp_id, from_eq_const, comp_const]
  rw [show lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) = (ι₀ : (Δ[0] : SSet.{u}) ⟶ _) from
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [lift_snd, ι₀_snd]),
    ι₀_commaCylinder, ← Category.assoc, ← Category.assoc, comp_const]
  exact yonedaEquiv_const x

/-- The arrow of a vertex ends at its image. -/
theorem δ_zero_commaArrowEdge (e : (comma (const (X := Δ[0]) x) q) _⦋0⦌) :
    C.δ 0 (commaArrowEdge e) = q.app _ ((comma.toProd _ q).app _ e).2 := by
  rw [commaArrowEdge, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc,
    comp_lift, Category.comp_id, from_eq_const, comp_const]
  rw [show lift (const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))
      (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) = (ι₁ : (Δ[0] : SSet.{u}) ⟶ _) from
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [lift_snd, ι₁_snd]),
    ι₁_commaCylinder, yonedaEquiv_symm_eq_const, ← Category.assoc, ← Category.assoc, const_comp,
    const_comp, const_comp, yonedaEquiv_const]
  rfl

/-- Along an edge of the comma object under an object the arrows differ by the image of the
edge. -/
theorem homMk_commaArrowEdge_comp {e e' : (comma (const (X := Δ[0]) x) q) _⦋0⦌} (s : Edge e e')
    {v v' : C _⦋0⦌} (a : Edge x v) (b : Edge v v') (a' : Edge x v')
    (ha : a.edge = commaArrowEdge e) (hb : b.edge = q.app _ ((comma.toProd _ q).app _ s.edge).2)
    (ha' : a'.edge = commaArrowEdge e') :
    Truncated.HomotopyCategory.homMk a.toTruncated ≫
        Truncated.HomotopyCategory.homMk b.toTruncated =
      Truncated.HomotopyCategory.homMk a'.toTruncated := by
  let Φ : Δ[1] ⊗ Δ[1] ⟶ C := commaCylinder (yonedaEquiv.symm s.edge)
  have hside : ∀ (i : Fin 2) v, (comma (const (X := Δ[0]) x) q).δ i s.edge = v →
      commaArrowEdge v = yonedaEquiv
        (lift (const (stdSimplex.obj₀Equiv.symm (i.succAbove (0 : Fin 1)))) (𝟙 Δ[1]) ≫ Φ) := by
    intro i v hv
    rw [commaArrowEdge, show commaCylinder (yonedaEquiv.symm v) = stdSimplex.δ i ▷ Δ[1] ≫ Φ by
      rw [← hv, ← SSet.δ_comp_yonedaEquiv_symm, commaCylinder_comp], ← Category.assoc,
      lift_whiskerRight, from_eq_const, const_comp]
    rfl
  have htop : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ Φ = const x := by
    change ι₀ ≫ Φ = _
    rw [ι₀_commaCylinder, ← Category.assoc, ← Category.assoc, comp_const]
  have hbot : q.app _ ((comma.toProd _ q).app _ s.edge).2 = yonedaEquiv
      (lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ Φ) := by
    change _ = yonedaEquiv (ι₁ ≫ Φ)
    rw [ι₁_commaCylinder, yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl
  let D : Edge x v' := Edge.mk (yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ Φ)) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, ← Category.assoc, comp_lift,
        Category.comp_id]
      have h := congrArg (fun φ : Δ[1] ⟶ C =>
        (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ φ) htop
      simp only [← Category.assoc, comp_lift, Category.comp_id, comp_const] at h
      rw [h]
      exact yonedaEquiv_const x) (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, ← Category.assoc, comp_lift,
        Category.comp_id, ← a'.tgt_eq, ha', hside 0 e' s.tgt_eq, ← stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.δ_zero_eq_const, ← Category.assoc, comp_lift, Category.comp_id, comp_const]
      rfl)
  obtain ⟨h₁, h₂⟩ := homMk_square Φ (Edge.id x) a' a b D
    (((const_app_edge x (yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm).trans
      (congrArg yonedaEquiv htop.symm))
    (ha'.trans (hside 0 e' s.tgt_eq)) (ha.trans (hside 1 e s.src_eq)) (hb.trans hbot) rfl
  rw [h₂, ← h₁]
  exact (congrArg (· ≫ _) (Truncated.HomotopyCategory.homMk_id
    (V := (truncation 2).obj C) x)).trans (Category.id_comp _)

end SSet

open SSet

namespace InfinityCat

/-- **A map from a compact object to a filtered colimit factors through one of the values.** -/
theorem IsColimitCocone.exists_factor_of_isCardinalCompact {K C : SSet.{u}}
    [SSet.Quasicategory C] {κ : Cardinal.{w}} {x y : C _⦋0⦌}
    (hx : SSet.IsCardinalCompact.{w} κ x) (hK : ∀ n, Small.{w} (K.obj n))
    (hfil : SSet.IsCardinalFiltered.{w} κ K) (hne : Nonempty (K _⦋0⦌)) {h : K ⊗ Δ[1] ⟶ C}
    (hh : IsColimitCocone h y) (f : Edge x y) :
    ∃ (k : K _⦋0⦌) (g : Edge x ((ι₀ ≫ h).app _ k)) (ℓ : Edge ((ι₀ ≫ h).app _ k) y),
      ℓ.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∧
      Truncated.HomotopyCategory.homMk g.toTruncated ≫
        Truncated.HomotopyCategory.homMk ℓ.toTruncated =
      Truncated.HomotopyCategory.homMk f.toTruncated := by
  obtain ⟨hy, -⟩ := id hh
  obtain ⟨c, hc, hca⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h y rfl hy
  have hcol : SSet.IsColimitCocone c := IsColimitCocone.sset (by rw [hc, hca]; exact hh)
  let q : Δ[1] ⊗ K ⟶ C := (β_ _ _).hom ≫ h
  have hw : IsWeakEquivalence (pullback.fst (comma.toProd (SSet.const (X := Δ[0]) x) q)
      (Δ[0] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) := by
    have e : coconeHomotopy c = q := by rw [coconeHomotopy_eq_braiding_coconeCylinder, hc]
    have key : ∀ q', q' = q → IsWeakEquivalence (pullback.fst (comma.toProd
          (SSet.const (X := Δ[0]) x) q')
          (Δ[0] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) →
        IsWeakEquivalence (pullback.fst (comma.toProd (SSet.const (X := Δ[0]) x) q)
          (Δ[0] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) := by
      rintro q' rfl h'
      exact h'
    exact key _ e (hx K hK _ c hfil hcol)
  let P := comma.toProd (SSet.const (X := Δ[0]) x) q
  let Good : (comma (SSet.const (X := Δ[0]) x) q) _⦋0⦌ → Prop := fun e =>
    (P.app _ e).2.1 = stdSimplex.obj₀Equiv.symm 1 → ∀ a : Edge x y, a.edge = commaArrowEdge e →
      ∃ (k : K _⦋0⦌) (g : Edge x ((ι₀ ≫ h).app _ k)) (ℓ : Edge ((ι₀ ≫ h).app _ k) y),
        ℓ.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ∧
        Truncated.HomotopyCategory.homMk g.toTruncated ≫
          Truncated.HomotopyCategory.homMk ℓ.toTruncated =
        Truncated.HomotopyCategory.homMk a.toTruncated
  have hy1 : ∀ k : K _⦋0⦌, h.app _ (k, stdSimplex.obj₀Equiv.symm 1) = y := fun k =>
    (congrArg (fun φ => φ.app (op ⦋0⦌) k) hy).trans (SSet.const_app_vertex _ _)
  have hconst : ∀ {e e'} (s : Edge (X := comma (SSet.const (X := Δ[0]) x) q) e e'),
      Good e = Good e' := by
    intro e e' s
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ : (∃ i, stdSimplex.obj₀Equiv.symm i = (P.app _ e).2.1) ∧
        ∃ j, stdSimplex.obj₀Equiv.symm j = (P.app _ e').2.1 :=
      ⟨stdSimplex.obj₀Equiv.symm.surjective _, stdSimplex.obj₀Equiv.symm.surjective _⟩
    let E : (Δ[1] : SSet.{u}) _⦋1⦌ := (P.app _ s.edge).2.1
    let eK : Edge (P.app _ e).2.2 (P.app _ e').2.2 := Edge.mk (P.app _ s.edge).2.2
      (congrArg (fun z : _ => z.2.2) (s.map P).src_eq)
      (congrArg (fun z : _ => z.2.2) (s.map P).tgt_eq)
    have hE₀ : stdSimplex.asOrderHom E 0 = i :=
      congrArg (fun z => stdSimplex.asOrderHom z 0)
        ((congrArg (fun z : _ => z.2.1) (s.map P).src_eq).trans hi.symm)
    have hE₁ : stdSimplex.asOrderHom E 1 = j :=
      congrArg (fun z => stdSimplex.asOrderHom z 0)
        ((congrArg (fun z : _ => z.2.1) (s.map P).tgt_eq).trans hj.symm)
    have hij : i ≤ j := hE₀ ▸ hE₁ ▸ (stdSimplex.asOrderHom E).monotone (Fin.zero_le _)
    have hinj : ∀ v, stdSimplex.obj₀Equiv.symm v =
        (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) → v = 1 := fun v hv =>
      stdSimplex.obj₀Equiv.symm.injective hv
    rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
    · -- over the diagram every property holds
      refine propext ⟨fun _ ht a ha => ?_, fun _ ht => absurd (hinj 0 (hi.trans ht)) (by decide)⟩
      obtain rfl : j = 1 := hinj j (hj.trans ht)
      let g : Edge x ((ι₀ ≫ h).app _ (P.app _ e).2.2) :=
        Edge.mk (commaArrowEdge e) (δ_one_commaArrowEdge e) ((δ_zero_commaArrowEdge e).trans
          (congrArg (fun t => h.app _ ((P.app _ e).2.2, t)) hi.symm))
      let ℓ : Edge ((ι₀ ≫ h).app _ (P.app _ e).2.2) y := Edge.mk
        (SSet.yonedaEquiv (lift (SSet.const (P.app _ e).2.2) (𝟙 Δ[1]) ≫ h))
        (δ_one_component h _) ((δ_zero_component h _).trans (hy1 _))
      refine ⟨_, g, ℓ, rfl, ?_⟩
      let Ψ : Δ[1] ⊗ Δ[1] ⟶ C := SSet.yonedaEquiv.symm eK.edge ▷ Δ[1] ≫ h
      have hEid : E = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) := SSet.stdSimplex.ext _ _ fun l => by
        fin_cases l
        exacts [hE₀, hE₁]
      let b : Edge ((ι₀ ≫ h).app _ (P.app _ e).2.2) y := Edge.mk
        (q.app _ ((P.app _ s.edge).2))
        ((δ_naturality_apply q 1 _).symm.trans (congrArg (fun z : _ => q.app (op ⦋0⦌) z.2)
          (s.map P).src_eq) |>.trans
          (congrArg (fun t => h.app _ ((P.app _ e).2.2, t)) hi.symm))
        ((δ_naturality_apply q 0 _).symm.trans (congrArg (fun z : _ => q.app (op ⦋0⦌) z.2)
          (s.map P).tgt_eq) |>.trans
          ((congrArg (fun t => h.app _ ((P.app _ e').2.2, t)) hj.symm).trans (hy1 _)))
      rw [← homMk_commaArrowEdge_comp s g b a rfl rfl ha]
      refine congrArg (_ ≫ ·) ?_
      have hbot : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ Ψ) =
          (Edge.id y).edge := by
        rw [← Category.assoc, lift_whiskerRight, Category.id_comp,
          show lift (SSet.yonedaEquiv.symm eK.edge) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
            SSet.yonedaEquiv.symm eK.edge ≫ ι₁ from
          CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc, ι₁_fst,
            Category.comp_id]) (by rw [lift_snd, Category.assoc, ι₁_snd, comp_const]), Category.assoc,
          hy, comp_const]
        exact const_app_edge y (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      obtain ⟨-, hsq⟩ := homMk_square Ψ
        (eK.map (ι₀ ≫ h)) (Edge.mk (SSet.yonedaEquiv (lift (SSet.const (P.app _ e').2.2) (𝟙 Δ[1]) ≫ h))
          (δ_one_component h _) ((δ_zero_component h _).trans (hy1 _)) :
            Edge ((ι₀ ≫ h).app _ (P.app _ e').2.2) y)
        ℓ (Edge.id y) b
        (by
          rw [← Category.assoc, lift_whiskerRight, Category.id_comp,
            show lift (SSet.yonedaEquiv.symm eK.edge) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
              SSet.yonedaEquiv.symm eK.edge ≫ ι₀ from
            CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc, ι₀_fst,
              Category.comp_id]) (by rw [lift_snd, Category.assoc, ι₀_snd, comp_const]),
            Category.assoc, yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
          rfl)
        (by
          rw [← Category.assoc, lift_whiskerRight, const_comp]
          refine congrArg (fun k => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) ?_
          exact eK.tgt_eq.symm.trans (congrArg (K.map · eK.edge)
            (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl))))
        (by
          rw [← Category.assoc, lift_whiskerRight, const_comp]
          refine congrArg (fun k => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) ?_
          exact eK.src_eq.symm.trans (congrArg (K.map · eK.edge)
            (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl))))
        hbot.symm
        (by
          rw [← Category.assoc, lift_whiskerRight, Category.id_comp]
          change h.app _ ((P.app _ s.edge).2.2, E) = _
          rw [hEid]
          exact congrArg (fun k => h.app (op ⦋1⦌) (k, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
            (Equiv.apply_symm_apply SSet.yonedaEquiv eK.edge).symm)
      exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
          (V := (truncation 2).obj C) y)).trans
        (Category.comp_id _)).symm.trans hsq
    · obtain rfl : j = 1 := le_antisymm (Fin.le_last _) hij
      have hb : q.app _ ((P.app _ s.edge).2) = (Edge.id y).edge := by
        change h.app _ ((P.app _ s.edge).2.2, E) = _
        have hE1 : E = (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1]).app _
            (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := SSet.stdSimplex.ext _ _ fun l => by
          fin_cases l
          exacts [hE₀, hE₁]
        rw [hE1]
        exact (congrArg (fun φ => φ.app (op ⦋1⦌) (P.app _ s.edge).2.2) hy).trans
          (const_app_edge y _)
      have hend : ∀ z, (P.app _ z).2.1 = stdSimplex.obj₀Equiv.symm 1 →
          C.δ 0 (commaArrowEdge z) = y := fun z hz =>
        (δ_zero_commaArrowEdge z).trans
          ((congrArg (fun t => h.app _ ((P.app _ z).2.2, t)) hz).trans (hy1 _))
      refine propext ⟨fun hg _ a' ha' => ?_, fun hg _ a ha => ?_⟩
      · let a : Edge x y := Edge.mk (commaArrowEdge e) (δ_one_commaArrowEdge e) (hend e hi.symm)
        obtain ⟨k, g, ℓ, hℓ, hf⟩ := hg hi.symm a rfl
        refine ⟨k, g, ℓ, hℓ, hf.trans ?_⟩
        rw [← homMk_commaArrowEdge_comp s a (Edge.id y) a' rfl hb.symm ha']
        exact (Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
          (V := (truncation 2).obj C) y).symm)
      · let a' : Edge x y := Edge.mk (commaArrowEdge e') (δ_one_commaArrowEdge e') (hend e' hj.symm)
        obtain ⟨k, g, ℓ, hℓ, hf⟩ := hg hj.symm a' rfl
        refine ⟨k, g, ℓ, hℓ, hf.trans ?_⟩
        rw [← homMk_commaArrowEdge_comp s a (Edge.id y) a' ha hb.symm rfl]
        exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id
          (V := (truncation 2).obj C) y)).trans (Category.comp_id _)
  -- test against a discrete simplicial set
  let γ : comma (SSet.const (X := Δ[0]) x) q ⟶ HigherCat.discrete.obj (ULift.{u} Prop) :=
    HigherCat.discreteHomEquiv.symm
      (π₀.lift (fun e => ULift.up (Good e)) fun _ _ s => congrArg ULift.up (hconst s))
  have hγ : ∀ e, γ.app (op ⦋0⦌) e = ULift.up (Good e) := fun e => by
    rw [← HigherCat.discreteHomEquiv_mk γ e, Equiv.apply_symm_apply]
    rfl
  let γ' : comma (SSet.const (X := Δ[0]) x) q ⟶ HigherCat.discrete.obj (ULift.{u} Prop) :=
    HigherCat.discreteHomEquiv.symm fun _ => ULift.up True
  have hγ' : ∀ e, γ'.app (op ⦋0⦌) e = ULift.up True := fun e => by
    rw [← HigherCat.discreteHomEquiv_mk γ' e, Equiv.apply_symm_apply]
  have := HigherCat.discrete_kanComplex (ULift.{u} Prop)
  have hfst : pullback.fst P (Δ[0] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫ γ =
      pullback.fst P (Δ[0] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ≫ γ' := by
    refine HigherCat.discreteHomEquiv.injective (funext fun z => ?_)
    obtain ⟨z, rfl⟩ := π₀.mk_surjective z
    rw [HigherCat.discreteHomEquiv_mk, HigherCat.discreteHomEquiv_mk]
    let z' := (pullback.fst P (Δ[0] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))).app
      (op ⦋0⦌) z
    refine (hγ z').trans (Eq.trans ?_ (hγ' z').symm)
    refine congrArg ULift.up (eq_true fun ht => absurd ?_ (by decide : ¬ (0 : Fin 2) = 1))
    have hz : (P.app (op ⦋0⦌) ((pullback.fst P (Δ[0] ◁ lift
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))).app (op ⦋0⦌) z)).2.1 =
          stdSimplex.obj₀Equiv.symm 0 :=
      (congrArg (fun φ : pullback P
          (Δ[0] ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) ⟶ Δ[0] ⊗ (Δ[1] ⊗ K) =>
        (φ.app (op ⦋0⦌) z).2.1) pullback.condition).trans
        (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) _)
    exact stdSimplex.obj₀Equiv.symm.injective (hz.symm.trans ht)
  have heq : γ = γ' := eq_of_eqvGen_homotopy_discrete ((hw _).2 γ γ' (by
    rw [hfst]
    exact .refl _))
  obtain ⟨k₀⟩ := hne
  obtain ⟨φ, hφ, hφP⟩ := exists_commaCylinder_eq (p := SSet.const (X := Δ[0]) x) (q := q)
    (lift (𝟙 (Δ[0] : SSet.{u})) (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (SSet.const k₀)))
    (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (by
      rw [← Category.assoc, ι₀_snd, const_comp, lift_fst_assoc, Category.id_comp]
      refine congrArg SSet.const ?_
      refine Eq.trans ?_ f.src_eq
      exact congrArg (C.map · f.edge) (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl)))
    (by
      rw [← Category.assoc, ι₁_snd, const_comp, lift_snd_assoc, ← Category.assoc]
      refine Eq.trans ?_ (congrArg (fun v => SSet.const v) (hy1 k₀)).symm |>.trans ?_
      · refine congrArg SSet.const (Eq.trans ?_ f.tgt_eq)
        exact congrArg (C.map · f.edge)
          (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext_zero_left _ _ rfl))
      · ext m z
        exact (NatTrans.naturality_apply h _ _).symm)
  let e : (comma (SSet.const (X := Δ[0]) x) q) _⦋0⦌ := SSet.yonedaEquiv φ
  have he : Good e := of_eq_true (congrArg ULift.down
    ((hγ e).symm.trans ((congrArg (fun g => g.app (op ⦋0⦌) e) heq).trans (hγ' e))))
  have ht : (P.app _ e).2.1 = stdSimplex.obj₀Equiv.symm 1 :=
    (congrArg (fun z : _ => z.2.1) ((SSet.yonedaEquiv_comp φ P).symm.trans
      (congrArg SSet.yonedaEquiv hφP))).trans
      (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
        (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))
  refine he ht f ?_
  rw [commaArrowEdge, Equiv.symm_apply_apply, hφ, lift_snd_assoc, Category.id_comp,
    Equiv.apply_symm_apply]

end InfinityCat
