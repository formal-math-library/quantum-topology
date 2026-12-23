import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.RelativeAdjoint.AdjunctionExtension
import Canon.Lemmas.InfinityCat.SegalConservative
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Pushouts in the homotopy category

A colimit cocone on a span in a quasicategory gives a weak pushout of the classes of its two
edges in the homotopy category: two classes that make a square with them factor through it.
The factorisation need not be unique.

## Main results

* `InfinityCat.exists_weakPushout`: the weak pushout, as the apex of a colimit cocone on a span.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

variable {C : SSet.{u}}

/-- The square that is a `2`-simplex with its last edge collapsed at the upper end. -/
def coneTriangleMap : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app _ := ↾fun st => SSet.stdSimplex.objMk
    ⟨fun l => (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) (SSet.stdSimplex.asOrderHom st.1 l)
        (SSet.stdSimplex.asOrderHom st.2 l), fun i j hij => by
      have key : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
          (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a b ≤ ![![0, 2], ![1, 2]] a' b' := by
        decide
      exact key _ _ _ _ ((SSet.stdSimplex.asOrderHom st.1).monotone hij)
        ((SSet.stdSimplex.asOrderHom st.2).monotone hij)⟩
  naturality _ _ _ := rfl

/-- A commutative triangle gives a cocone on its first edge. -/
theorem exists_edgeCocone {x y z : C _⦋0⦌} {r : Edge x y} {p : Edge y z} {d : Edge x z}
    (σ : Edge.CompStruct r p d) :
    ∃ Q : Δ[1] ⊗ Δ[1] ⟶ C, ι₀ ≫ Q = SSet.yonedaEquiv.symm r.edge ∧ ι₁ ≫ Q = SSet.const z ∧
      (SSet.stdSimplex.δ 1 ▷ Δ[1]) ≫ Q = snd _ _ ≫ SSet.yonedaEquiv.symm d.edge ∧
      SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ Q) = d.edge ∧
      SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ Q) = p.edge := by
  have face : ∀ (i : Fin 3) (e : C _⦋1⦌), C.δ i σ.simplex = e →
      SSet.yonedaEquiv.symm e = SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm σ.simplex := fun i e he => by
    rw [SSet.δ_comp_yonedaEquiv_symm]
    exact congrArg _ he.symm
  refine ⟨coneTriangleMap ≫ SSet.yonedaEquiv.symm σ.simplex, ?_, ?_, ?_, ?_, ?_⟩
  · rw [face 2 _ σ.d₂, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ q : Fin 2,
      (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) q 0 = (2 : Fin 3).succAbove q) _
  · have e : (ι₁ : (Δ[1] : SSet.{u}) ⟶ _) ≫ coneTriangleMap =
        SSet.const ((SSet.stdSimplex.δ (1 : Fin 3)).app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
      refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      exact (by decide : ∀ q : Fin 2,
        (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) q 1 = (1 : Fin 3).succAbove 1) _
    rw [← Category.assoc, e, const_comp]
    refine congrArg SSet.const ?_
    exact (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ C => ψ.app _ (SSet.stdSimplex.obj₀Equiv.symm 1))
      (face 1 _ σ.d₁)).symm.trans ((yonedaEquiv_symm_app_one d.edge).trans d.tgt_eq)
  · rw [face 1 _ σ.d₁, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ _) ?_
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    have h0 : ∀ q : Fin 1, (1 : Fin 2).succAbove q = 0 := by decide
    change (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3)
      ((1 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom a.1 l)) (SSet.stdSimplex.asOrderHom a.2 l) =
        (1 : Fin 3).succAbove (SSet.stdSimplex.asOrderHom a.2 l)
    rw [h0]
    exact (by decide : ∀ q : Fin 2,
      (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) 0 q = (1 : Fin 3).succAbove q) _
  · rw [← σ.d₁, ← SSet.yonedaEquiv.apply_symm_apply (C.δ 1 σ.simplex), face 1 _ rfl, ← Category.assoc]
    refine congrArg SSet.yonedaEquiv (congrArg (· ≫ _) ?_)
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ q : Fin 2,
      (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) 0 q = (1 : Fin 3).succAbove q) _
  · rw [← σ.d₀, ← SSet.yonedaEquiv.apply_symm_apply (C.δ 0 σ.simplex), face 0 _ rfl, ← Category.assoc]
    refine congrArg SSet.yonedaEquiv (congrArg (· ≫ _) ?_)
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun a => ?_)
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    exact (by decide : ∀ q : Fin 2,
      (![![0, 2], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) 1 q = (0 : Fin 3).succAbove q) _

variable [Quasicategory C]

/-- The components of a transformation to a constant map commute with the edges of its source. -/
theorem homMk_comp_of_component_square {K : SSet.{u}} {φ : K ⟶ C} {x : C _⦋0⦌}
    (h : K ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ h = φ) (h₁ : ι₁ ≫ h = SSet.const x) {v w : K _⦋0⦌}
    (ε : Edge v w) :
    HomotopyCategory.homMk (ε.map φ).toTruncated ≫
        HomotopyCategory.homMk
          ((component h h₀ h₁ w).ofEq rfl (const_app_vertex x w)).toTruncated =
      HomotopyCategory.homMk
        ((component h h₀ h₁ v).ofEq rfl (const_app_vertex x v)).toTruncated := by
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (component h h₀ h₁ v).toTruncated ≫
      HomotopyCategory.homMk (ε.map (SSet.const x)).toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ d).2 hd.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (ε.map φ) (component h h₀ h₁ w) d).2
    ((homMk_component_square h h₀ h₁ ε).symm.trans hd.symm)
  let d' : Edge (φ.app _ v) x := d.ofEq rfl (const_app_vertex x w)
  refine (HomotopyCategory.homMk_comp_homMk
    (t.ofEq (f₀₁ := ε.map φ) (f₁₂ := (component h h₀ h₁ w).ofEq rfl (const_app_vertex x w))
      (f₀₂ := d') rfl rfl rfl).toTruncated).trans ?_
  refine (HomotopyCategory.homMk_comp_homMk
    (s.ofEq (f₀₁ := (component h h₀ h₁ v).ofEq rfl (const_app_vertex x v)) (f₁₂ := Edge.id x)
      (f₀₂ := d') rfl (const_app_one x ε.edge) rfl).toTruncated).symm.trans ?_
  exact (congrArg _ (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)

/-- The factorisation of a cocone through a colimit cocone, at a vertex of the shape. -/
theorem homMk_leg_comp {K : SSet.{u}} {φ : K ⟶ C} {x z : C _⦋0⦌} (h : K ⊗ Δ[1] ⟶ C)
    (h₀ : ι₀ ≫ h = φ) (h₁ : ι₁ ≫ h = SSet.const x) (c : K ⊗ Δ[1] ⟶ C) (c₀ : ι₀ ≫ c = φ)
    (c₁ : ι₁ ≫ c = SSet.const z) {t : Edge x z}
    (ht : cls h h₀ h₁ ≫ constCls K t = cls c c₀ c₁) (v : K _⦋0⦌) (P : Edge (φ.app _ v) z)
    (hP : SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ c) = P.edge) :
    HomotopyCategory.homMk ((component h h₀ h₁ v).ofEq rfl (const_app_vertex x v)).toTruncated ≫
        HomotopyCategory.homMk t.toTruncated = HomotopyCategory.homMk P.toTruncated := by
  obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 ht
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (a₀ := h₀) (a₁ := h₁)
    (b₀ := ι₀_constEdge t) (b₁ := ι₁_constEdge t) (c₀ := c₀) (c₁ := c₁) s₂ s₀ s₁ v
  refine HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.ofEq (f₀₁ := (component h h₀ h₁ v).ofEq rfl (const_app_vertex x v))
      (f₁₂ := t) (f₀₂ := P) s
      rfl ?_ hP).toTruncated
  change SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ snd K Δ[1] ≫
    SSet.yonedaEquiv.symm t.edge) = t.edge
  rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]

/-- **Weak pushouts.**  A colimit cocone on the span of two edges gives a commutative square of
their classes through which every commutative square on them factors. -/
theorem exists_weakPushout (hC : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) {k b y : C _⦋0⦌}
    (r : Edge k b) (s : Edge k y) :
    ∃ (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌)
      (i : HomotopyCategory.mk (V := (truncation 2).obj C) b ⟶ HomotopyCategory.mk x)
      (j : HomotopyCategory.mk (V := (truncation 2).obj C) y ⟶ HomotopyCategory.mk x),
      IsColimitCocone h x ∧
      (∀ v, (ι₀ ≫ h).app _ v = k ∨ (ι₀ ≫ h).app _ v = b ∨ (ι₀ ≫ h).app _ v = y) ∧
      HomotopyCategory.homMk r.toTruncated ≫ i = HomotopyCategory.homMk s.toTruncated ≫ j ∧
      ∀ (z : C _⦋0⦌) (p : HomotopyCategory.mk (V := (truncation 2).obj C) b ⟶ HomotopyCategory.mk z)
        (q : HomotopyCategory.mk (V := (truncation 2).obj C) y ⟶ HomotopyCategory.mk z),
        HomotopyCategory.homMk r.toTruncated ≫ p = HomotopyCategory.homMk s.toTruncated ≫ q →
          ∃ t, i ≫ t = p ∧ j ≫ t = q := by
  let φ : (Λ[2, 0] : SSet.{u}) ⟶ C :=
    horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm r.edge) (SSet.yonedaEquiv.symm s.edge) (by
      simp only [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq])
  have hr : horn₂₀.ι₀₁ ≫ φ = SSet.yonedaEquiv.symm r.edge := horn₂₀.isPushout.inl_desc _ _ _
  have hs : horn₂₀.ι₀₂ ≫ φ = SSet.yonedaEquiv.symm s.edge := horn₂₀.isPushout.inr_desc _ _ _
  -- the three vertices of the span, and its two edges
  let v₀ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := horn₂₀.ι₀₁.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)
  let v₁ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := horn₂₀.ι₀₁.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)
  let v₂ : (Λ[2, 0] : SSet.{u}) _⦋0⦌ := horn₂₀.ι₀₂.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)
  have hk : φ.app _ v₀ = k :=
    (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ C => ψ.app _ (SSet.stdSimplex.obj₀Equiv.symm 0)) hr).trans
      ((yonedaEquiv_symm_app_zero r.edge).trans r.src_eq)
  have hb : φ.app _ v₁ = b :=
    (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ C => ψ.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) hr).trans
      ((yonedaEquiv_symm_app_one r.edge).trans r.tgt_eq)
  have hy : φ.app _ v₂ = y :=
    (congrArg (fun ψ : (Δ[1] : SSet.{u}) ⟶ C => ψ.app _ (SSet.stdSimplex.obj₀Equiv.symm 1)) hs).trans
      ((yonedaEquiv_symm_app_one s.edge).trans s.tgt_eq)
  have hv : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂ := fun v => by
    obtain ⟨a, ha⟩ : ∃ a, SSet.stdSimplex.asOrderHom v.1 0 = a := ⟨_, rfl⟩
    have hext : ∀ w : (Λ[2, 0] : SSet.{u}) _⦋0⦌, SSet.stdSimplex.asOrderHom w.1 0 = a → v = w :=
      fun w hw => Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by
        fin_cases l; exact ha.trans hw.symm)
    fin_cases a
    · exact Or.inl (hext _ rfl)
    · exact Or.inr (Or.inl (hext _ rfl))
    · exact Or.inr (Or.inr (hext _ rfl))
  let e₁ : Edge v₀ v₁ := Edge.mk (horn₂₀.ι₀₁.app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
    ((NatTrans.naturality_apply horn₂₀.ι₀₁ _ _).symm.trans (congrArg (horn₂₀.ι₀₁.app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)))
    ((NatTrans.naturality_apply horn₂₀.ι₀₁ _ _).symm.trans (congrArg (horn₂₀.ι₀₁.app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)))
  let e₂ : Edge v₀ v₂ := Edge.mk (horn₂₀.ι₀₂.app _ (SSet.yonedaEquiv (𝟙 Δ[1])))
    ((NatTrans.naturality_apply horn₂₀.ι₀₂ _ _).symm.trans
      (Eq.trans (congrArg (horn₂₀.ι₀₂.app _) (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
        (Subtype.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl) :
          horn₂₀.ι₀₂.app _ (SSet.stdSimplex.obj₀Equiv.symm 0) = v₀)))
    ((NatTrans.naturality_apply horn₂₀.ι₀₂ _ _).symm.trans (congrArg (horn₂₀.ι₀₂.app _)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)))
  have hedge : ∀ (ψ : (Δ[1] : SSet.{u}) ⟶ C) (e : C _⦋1⦌), ψ = SSet.yonedaEquiv.symm e →
      ψ.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = e := fun ψ e hψ => by
    rw [hψ, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have he₁ : (e₁.map φ).ofEq hk hb = r := Edge.ext (hedge _ _ hr)
  have he₂ : (e₂.map φ).ofEq hk hy = s := Edge.ext (hedge _ _ hs)
  obtain ⟨h, x, h₀, hh⟩ := hC φ
  obtain ⟨h₁, -⟩ := id hh
  let leg : ∀ {v : (Λ[2, 0] : SSet.{u}) _⦋0⦌} {a : C _⦋0⦌}, φ.app _ v = a → Edge a x :=
    fun {v a} e => (component h h₀ h₁ v).ofEq e (const_app_vertex x v)
  have nat : ∀ {v w : (Λ[2, 0] : SSet.{u}) _⦋0⦌} {a c : C _⦋0⦌} (ε : Edge v w)
      (ea : φ.app _ v = a) (ec : φ.app _ w = c),
      HomotopyCategory.homMk ((ε.map φ).ofEq ea ec).toTruncated ≫
        HomotopyCategory.homMk (leg ec).toTruncated =
      HomotopyCategory.homMk (leg ea).toTruncated := by
    intro v w a c ε ea ec
    subst ea ec
    exact homMk_comp_of_component_square h h₀ h₁ ε
  refine ⟨h, x, HomotopyCategory.homMk (leg hb).toTruncated,
    HomotopyCategory.homMk (leg hy).toTruncated, hh, fun v => ?_, ?_, fun z p q hpq => ?_⟩
  · rcases hv v with rfl | rfl | rfl <;> rw [h₀]
    · exact Or.inl hk
    · exact Or.inr (Or.inl hb)
    · exact Or.inr (Or.inr hy)
  · have n₁ := nat e₁ hk hb
    have n₂ := nat e₂ hk hy
    rw [he₁] at n₁
    rw [he₂] at n₂
    exact n₁.trans n₂.symm
  · obtain ⟨P, rfl⟩ := TwoCells.exists_homMk_eq p
    obtain ⟨Q, rfl⟩ := TwoCells.exists_homMk_eq q
    obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk P.toTruncated)
    obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff r P d).2 hd.symm
    obtain ⟨τ⟩ := (TwoCells.nonempty_compStruct_iff s Q d).2 (hpq.symm.trans hd.symm)
    obtain ⟨A, A₀, A₁, Ad, Ak, Ab⟩ := exists_edgeCocone σ
    obtain ⟨B, B₀, B₁, Bd, -, By⟩ := exists_edgeCocone τ
    have hpo := horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{u}))
    let c : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ C := hpo.desc A B (Ad.trans Bd.symm)
    have c₀₁ : horn₂₀.ι₀₁ ▷ Δ[1] ≫ c = A := hpo.inl_desc A B (Ad.trans Bd.symm)
    have c₀₂ : horn₂₀.ι₀₂ ▷ Δ[1] ≫ c = B := hpo.inr_desc A B (Ad.trans Bd.symm)
    have c₀ : ι₀ ≫ c = φ := by
      refine horn₂₀.isPushout.hom_ext ?_ ?_
      · rw [← ι₀_comp_assoc, c₀₁, A₀, hr]
      · rw [← ι₀_comp_assoc, c₀₂, B₀, hs]
    have c₁ : ι₁ ≫ c = SSet.const z := by
      refine horn₂₀.isPushout.hom_ext ?_ ?_
      · rw [← ι₁_comp_assoc, c₀₁, A₁, comp_const]
      · rw [← ι₁_comp_assoc, c₀₂, B₁, comp_const]
    obtain ⟨t, ht⟩ := hh.exists_cls_comp_constCls_eq h₀ h₁ (cls c c₀ c₁)
    have key : ∀ {v : (Λ[2, 0] : SSet.{u}) _⦋0⦌} {a : C _⦋0⦌} (ea : φ.app _ v = a) (P' : Edge a z),
        SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ c) = P'.edge →
        HomotopyCategory.homMk (leg ea).toTruncated ≫ HomotopyCategory.homMk t.toTruncated =
          HomotopyCategory.homMk P'.toTruncated := by
      intro v a ea P' hP'
      subst ea
      exact homMk_leg_comp h h₀ h₁ c c₀ c₁ ht v P' hP'
    refine ⟨HomotopyCategory.homMk t.toTruncated, key hb P ?_, key hy Q ?_⟩
    · refine Eq.trans ?_ Ab
      rw [← c₀₁, ← Category.assoc, lift_whiskerRight, const_comp]
    · refine Eq.trans ?_ By
      rw [← c₀₂, ← Category.assoc, lift_whiskerRight, const_comp]

end InfinityCat
