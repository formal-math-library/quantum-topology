import Canon.Lemmas.InfinityCat.SpacesPoint
import Canon.Lemmas.SSet.CocycleLoop
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Mathlib.Algebra.Field.ZMod

/-!
# Universal elements and presheaves without one

An isomorphism of simplicial sets has the identities as universal arrows.  On a set of objects a
morphism joins only equal objects.  In the Kan complex `K` of two-cocycles of `ℤ/2` there is
exactly one morphism between any two objects, but the space of endomorphisms of an object has a
loop, the cup product of the two steps of the square, that is not null-homotopic.

## Main results

* `InfinityCat.RepresentableExamples.isUniversalArrow_iso`
* `InfinityCat.RepresentableExamples.hom_ext_const`
* `InfinityCat.RepresentableExamples.subsingleton_edge`,
  `InfinityCat.RepresentableExamples.nonempty_edge`
* `InfinityCat.RepresentableExamples.isEmpty_homotopy_id_const`
-/

universe u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace RepresentableExamples

open MapSpace

/-- A map into a mapping space is determined by its family. -/
theorem eq_of_family_eq {C M : SSet.{u}} {a b : C _⦋0⦌} {φ φ' : M ⟶ SSet.mapSpace C a b}
    (h : family φ = family φ') : φ = φ' := by
  refine Limits.pullback.hom_ext (MonoidalClosed.uncurry_injective ?_)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  ext m p
  exact congrArg (fun f => f.app m (p.2, p.1)) h

/-- The family of identities of an object is constant. -/
theorem snd_id_edge {C : SSet.{u}} (M : SSet.{u}) (x : C _⦋0⦌) :
    snd M Δ[1] ≫ SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const x := by
  ext m p
  exact ((Functor.map_comp_apply C _ _ x).symm).trans (congrArg (fun t => C.map t x)
    (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

/-- The identities are universal arrows to an isomorphism. -/
theorem isUniversalArrow_iso {C D : SSet.{u}} (e : D ≅ C) (d : D _⦋0⦌) :
    IsUniversalArrow e.hom (Edge.id (e.hom.app _ d)) := by
  intro y
  have hinv : ∀ z : D _⦋0⦌, e.inv.app _ (e.hom.app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) z
  obtain ⟨φ, hφ⟩ := exists_family_eq (a := e.hom.app _ d) (b := e.hom.app _ y)
    (mapSpaceEval D d y ≫ e.hom) (by rw [ι₀_eval_assoc, const_comp])
    (by rw [ι₁_eval_assoc, const_comp])
  obtain ⟨ψ, hψ⟩ := exists_family_eq (a := d) (b := y)
    (mapSpaceEval C (e.hom.app _ d) (e.hom.app _ y) ≫ e.inv)
    (by rw [ι₀_eval_assoc, const_comp, hinv]) (by rw [ι₁_eval_assoc, const_comp, hinv])
  have face : ∀ i : Fin 2,
      (SSet.mapSpace D d y ◁ stdSimplex.δ i.castSucc) ≫
        (_ ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) = 𝟙 _ := by
    intro i
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_id]
    refine congrArg (_ ◁ ·) ?_
    refine ((CategoryTheory.Functor.map_comp SSet.stdSimplex _ _).symm.trans ?_).trans
      (CategoryTheory.Functor.map_id SSet.stdSimplex _)
    exact congrArg _ (by fin_cases i <;> decide)
  refine ⟨φ, ⟨(_ ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫
    mapSpaceEval D d y ≫ e.hom, ?_, ?_, ?_⟩, ψ, ⟨RelativeMorphism.Homotopy.ofEq (congrArg
      RelativeMorphism.botEquiv.symm (eq_of_family_eq ?_))⟩,
    ⟨RelativeMorphism.Homotopy.ofEq (congrArg
      RelativeMorphism.botEquiv.symm (eq_of_family_eq ?_))⟩⟩
  · have h : (SSet.mapSpace D d y ◁ SSet.stdSimplex.δ (2 : Fin 3)) ≫
        (_ ◁ SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) = fst _ _ ≫ ι₀ := by
      ext m p
      · rfl
      · refine SSet.stdSimplex.ext _ _ fun l => ?_
        change Fin.predAbove (0 : Fin 2)
          ((2 : Fin 3).succAbove (SSet.stdSimplex.asOrderHom p.2 l)) = 0
        generalize SSet.stdSimplex.asOrderHom p.2 l = i
        fin_cases i <;> rfl
    rw [reassoc_of% h, ι₀_eval_assoc, const_comp, comp_const, snd_id_edge]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapSpaceEval D d y ≫ e.hom)
      (face 0)).trans (Category.id_comp _))
  · exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapSpaceEval D d y ≫ e.hom)
      (face 1)).trans (Category.id_comp _))).trans hφ.symm
  · rw [family_id, family_comp, hψ, ← Category.assoc, ← family, hφ, Category.assoc,
      e.hom_inv_id, Category.comp_id]
  · rw [family_id, family_comp, hφ, ← Category.assoc, ← family, hψ, Category.assoc,
      e.inv_hom_id, Category.comp_id]

section Discrete

variable {S : Type u}

/-- Two maps from a cylinder to a set that agree at both ends are equal. -/
theorem hom_ext_const {M : SSet.{u}}
    (f g : M ⊗ Δ[1] ⟶ (Functor.const SimplexCategoryᵒᵖ).obj S)
    (h₀ : ι₀ ≫ f = ι₀ ≫ g) (h₁ : ι₁ ≫ f = ι₁ ≫ g) : f = g := by
  ext ⟨⟨n⟩⟩ p
  let θ : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ 0
  refine (NatTrans.naturality_apply f θ.op p).symm.trans (Eq.trans ?_
    (NatTrans.naturality_apply g θ.op p))
  generalize (M ⊗ Δ[1]).map θ.op p = q
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, q.2 0 = i := ⟨_, rfl⟩
  fin_cases i
  · rw [show q = (ι₀ : M ⟶ M ⊗ Δ[1]).app _ q.1 from Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact hi)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) _
  · rw [show q = (ι₁ : M ⟶ M ⊗ Δ[1]).app _ q.1 from Prod.ext rfl
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; exact hi)]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) _

end Discrete

/-- The coefficients `ℤ/2`. -/
abbrev Coeff : Type (w + 1) := ULift.{w + 1} (ZMod 2)

/-- The Kan complex of two-cocycles of `ℤ/2`. -/
abbrev K : SSet.{w + 1} := cocycleSpace Coeff.{w} 2

/-- The Kan complex of two-cocycles, as the opposite of its opposite. -/
def toK : K.{w}.op.op ≅ K.{w} :=
  opFunctorCompOpFunctorIso.app K.{w}

/-- The coboundary of a two-cochain, written out. -/
theorem coboundary_two {X : SSet.{w + 1}} (f : X _⦋2⦌ → Coeff.{w}) (p : X _⦋3⦌) :
    (coboundary f p).down = (f (X.δ 0 p)).down - (f (X.δ 1 p)).down + (f (X.δ 2 p)).down -
      (f (X.δ 3 p)).down := by
  simp [coboundary, Fin.sum_univ_four, sub_eq_add_neg]

/-- A two-cocycle of the interval takes on a triangle its value on the constant triangle at
the middle vertex. -/
theorem cocycle_apply_eq (c : K.{w} _⦋1⦌) (s : (Δ[1] : SSet.{w + 1}) _⦋2⦌) :
    c.1 s = c.1 (SSet.stdSimplex.objMk (OrderHom.const _ (s 1))) := by
  let v : (Fin 3 →o Fin 2) → ZMod 2 := fun f => (c.1 (SSet.stdSimplex.objMk f)).down
  have hc := c.2
  rw [AddMonoidHom.mem_ker, coboundaryHom_apply] at hc
  have rel : ∀ (f : Fin 4 →o Fin 2) (f₀ f₁ f₂ f₃ : Fin 3 →o Fin 2),
      (∀ l, f (Fin.succAbove 0 l) = f₀ l) → (∀ l, f (Fin.succAbove 1 l) = f₁ l) →
      (∀ l, f (Fin.succAbove 2 l) = f₂ l) → (∀ l, f (Fin.succAbove 3 l) = f₃ l) →
      v f₀ - v f₁ + v f₂ - v f₃ = 0 := by
    intro f f₀ f₁ f₂ f₃ h₀ h₁ h₂ h₃
    rw [← OrderHom.ext (f.comp (Fin.succAboveOrderEmb 0).toOrderHom) f₀ (funext h₀),
      ← OrderHom.ext (f.comp (Fin.succAboveOrderEmb 1).toOrderHom) f₁ (funext h₁),
      ← OrderHom.ext (f.comp (Fin.succAboveOrderEmb 2).toOrderHom) f₂ (funext h₂),
      ← OrderHom.ext (f.comp (Fin.succAboveOrderEmb 3).toOrderHom) f₃ (funext h₃)]
    have := congrArg ULift.down (congrFun hc (SSet.stdSimplex.objMk f))
    rw [coboundary_two] at this
    exact this
  have r₀ := rel ⟨![0, 0, 0, 1], by decide⟩ ⟨![0, 0, 1], by decide⟩ ⟨![0, 0, 1], by decide⟩
    ⟨![0, 0, 1], by decide⟩ (OrderHom.const _ 0) (by decide) (by decide) (by decide) (by decide)
  have r₁ := rel ⟨![0, 1, 1, 1], by decide⟩ (OrderHom.const _ 1) ⟨![0, 1, 1], by decide⟩
    ⟨![0, 1, 1], by decide⟩ ⟨![0, 1, 1], by decide⟩ (by decide) (by decide) (by decide) (by decide)
  have cases : ∀ i j k : Fin 2, i ≤ j → j ≤ k →
      (i = j ∧ j = k) ∨ (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 0 ∧ j = 1 ∧ k = 1) := by decide
  obtain ⟨h, h'⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ := cases (s 0) (s 1) (s 2)
    ((SSet.stdSimplex.asOrderHom s).monotone (by decide))
    ((SSet.stdSimplex.asOrderHom s).monotone (by decide))
  · refine congrArg c.1 (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases l
    exacts [h, rfl, h'.symm]
  · refine ULift.ext _ _ (Eq.trans (congrArg (fun t => (c.1 t).down)
      (SSet.stdSimplex.ext s (SSet.stdSimplex.objMk ⟨![0, 0, 1], by decide⟩) fun l => ?_)) ?_)
    · fin_cases l
      exacts [h, h', h'']
    · rw [h']
      linear_combination r₀
  · refine ULift.ext _ _ (Eq.trans (congrArg (fun t => (c.1 t).down)
      (SSet.stdSimplex.ext s (SSet.stdSimplex.objMk ⟨![0, 1, 1], by decide⟩) fun l => ?_)) ?_)
    · fin_cases l
      exacts [h, h', h'']
    · rw [h']
      linear_combination -r₁

/-- A morphism of `K` is determined by its ends. -/
theorem subsingleton_edge (a b : K.{w}.op.op _⦋0⦌) : Subsingleton (Edge a b) := by
  refine ⟨fun g₁ g₂ => Edge.ext ((ConcreteCategory.bijective_of_isIso
    (toK.hom.app (op ⦋1⦌))).1 (Subtype.ext (funext fun s => ?_)))⟩
  have key : ∀ i, K.{w}.δ i (toK.hom.app _ g₁.edge) = K.{w}.δ i (toK.hom.app _ g₂.edge) := by
    intro i
    rw [← δ_naturality_apply, ← δ_naturality_apply]
    refine congrArg (toK.hom.app _) ?_
    fin_cases i
    · exact g₁.tgt_eq.trans g₂.tgt_eq.symm
    · exact g₁.src_eq.trans g₂.src_eq.symm
  have restrict : ∀ (c : K.{w} _⦋1⦌) (i : Fin 2),
      c.1 (SSet.stdSimplex.objMk (OrderHom.const _ i)) =
        (K.δ i.rev c).1 (SSet.stdSimplex.objMk (OrderHom.const _ 0)) := fun c i => by
    refine congrArg c.1 (SSet.stdSimplex.ext _ _ fun l => ?_)
    fin_cases i <;> rfl
  rw [cocycle_apply_eq, cocycle_apply_eq (toK.hom.app _ g₂.edge), restrict, restrict, key]

/-- Any two objects of `K` are joined by a morphism. -/
theorem nonempty_edge (a b : K.{w}.op.op _⦋0⦌) : Nonempty (Edge a b) := by
  let p : (Δ[0] : SSet.{w + 1}) _⦋2⦌ :=
    (Δ[0] : SSet.{w + 1}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm 0)
  have hp : ∀ s : (Δ[0] : SSet.{w + 1}) _⦋2⦌, s = p :=
    fun s => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  let a' : K.{w} _⦋0⦌ := toK.hom.app _ a
  let b' : K.{w} _⦋0⦌ := toK.hom.app _ b
  let c : K.{w} _⦋1⦌ := ⟨fun s => if s 1 = 0 then a'.1 p else b'.1 p, by
    rw [AddMonoidHom.mem_ker, coboundaryHom_apply]
    funext y
    refine ULift.ext _ _ ?_
    rw [coboundary_two]
    change (if y 2 = 0 then _ else _ : Coeff.{w}).down -
      (if y 2 = 0 then _ else _ : Coeff.{w}).down +
      (if y 1 = 0 then _ else _ : Coeff.{w}).down - (if y 1 = 0 then _ else _ : Coeff.{w}).down = 0
    rw [sub_self, zero_add, sub_self]⟩
  have hd₁ : K.{w}.δ 1 c = a' := Subtype.ext (funext fun s => by
    rw [hp s]
    refine Eq.trans (show _ = (if ((SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))).app
      (op ⦋2⦌) p) 1 = 0 then a'.1 p else b'.1 p) from rfl) (if_pos ?_)
    rfl)
  have hd₀ : K.{w}.δ 0 c = b' := Subtype.ext (funext fun s => by
    rw [hp s]
    refine Eq.trans (show _ = (if ((SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))).app
      (op ⦋2⦌) p) 1 = 0 then a'.1 p else b'.1 p) from rfl) (if_neg ?_)
    exact Fin.zero_ne_one.symm)
  have hinv : ∀ z : K.{w}.op.op _⦋0⦌, toK.inv.app _ (toK.hom.app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app toK.hom_inv_id (op ⦋0⦌)) z
  exact ⟨Edge.mk (toK.inv.app _ c)
    (by rw [← δ_naturality_apply, hd₁]; exact hinv a)
    (by rw [← δ_naturality_apply, hd₀]; exact hinv b)⟩

/-- The cup product of the steps of the two sides of the square. -/
def cup (p : (Δ[1] ⊗ Δ[1] : SSet.{w + 1}) _⦋2⦌) : Coeff.{w} :=
  ULift.up ((((p.1 1).val : ZMod 2) - ((p.1 0).val : ZMod 2)) *
    (((p.2 2).val : ZMod 2) - ((p.2 1).val : ZMod 2)))

/-- The cup product of the steps is a cocycle. -/
theorem coboundary_cup : coboundary cup.{w} = 0 := by
  funext p
  refine ULift.ext _ _ ?_
  rw [coboundary_two]
  change (((p.1 2).val : ZMod 2) - ((p.1 1).val : ZMod 2)) *
        (((p.2 3).val : ZMod 2) - (p.2 2).val) -
    (((p.1 2).val : ZMod 2) - ((p.1 0).val : ZMod 2)) * (((p.2 3).val : ZMod 2) - (p.2 2).val) +
    (((p.1 1).val : ZMod 2) - ((p.1 0).val : ZMod 2)) * (((p.2 3).val : ZMod 2) - (p.2 1).val) -
    (((p.1 1).val : ZMod 2) - ((p.1 0).val : ZMod 2)) * (((p.2 2).val : ZMod 2) - (p.2 1).val) = 0
  ring

/-- The set of two objects, as a simplicial set. -/
abbrev twoObjects : SSet.{w + 1} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{w + 1} Bool)

/-- No space of endomorphisms in `K` is contractible: its identity is not homotopic to a
constant map. -/
theorem isEmpty_homotopy_id_const (o : K.{w}.op.op _⦋0⦌)
    (v : (SSet.mapSpace K.{w}.op.op o o) _⦋0⦌) :
    IsEmpty (SSet.Homotopy (𝟙 (SSet.mapSpace K.{w}.op.op o o)) (SSet.const v)) := by
  refine ⟨fun H => ?_⟩
  have : K.{w}.op.Quasicategory :=
    have := cocycleSpace.kanComplex (A := Coeff.{w}) (n := 2)
    JoyalHorn.quasicategory_op
  have : K.{w}.op.op.Quasicategory := JoyalHorn.quasicategory_op
  have hK : ∀ {X : SSet.{w + 1}} {f g : X ⟶ K.{w}.op.op},
      pullCochain (f ≫ toK.hom) cocycleSpace.gen = pullCochain (g ≫ toK.hom) cocycleSpace.gen →
        f = g := fun h => (cancel_mono toK.hom).1 (cocycleSpace.hom_ext h)
  let k : Coeff.{w} := (toK.hom.app _ o).1 ((Δ[0] : SSet.{w + 1}).map
    (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0))
  have hconst : ∀ {X : SSet.{w + 1}},
      pullCochain ((SSet.const o : X ⟶ K.{w}.op.op) ≫ toK.hom) cocycleSpace.gen =
        fun _ => k := by
    intro X
    rw [const_comp]
    funext s
    exact congrArg (toK.hom.app _ o).1
      (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))
  obtain ⟨G, hG⟩ : ∃ G : (Δ[1] ⊗ Δ[1] : SSet.{w + 1}) ⟶ K.{w}.op.op,
      pullCochain (G ≫ toK.hom) cocycleSpace.gen = cup.{w} + fun _ => k :=
    ⟨cocycleSpace.lift (cup.{w} + pullCochain (SSet.const o ≫ toK.hom) cocycleSpace.gen) (by
        rw [← coboundaryHom_apply, map_add, coboundaryHom_apply, coboundaryHom_apply,
          coboundary_cup, cocycleSpace.coboundary_pullCochain_gen, add_zero]) ≫ toK.inv, by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, cocycleSpace.pullCochain_lift,
        hconst]⟩
  obtain ⟨f, hf⟩ := exists_family_eq (a := o) (b := o) G
    (hK (by
      rw [hconst, Category.assoc, pullCochain_comp, hG]
      funext s
      refine ULift.ext _ _ ?_
      exact (congrArg (· + k.down) (mul_eq_zero_of_right _ (sub_self _))).trans (zero_add _)))
    (hK (by
      rw [hconst, Category.assoc, pullCochain_comp, hG]
      funext s
      refine ULift.ext _ _ ?_
      exact (congrArg (· + k.down) (mul_eq_zero_of_right _ (sub_self _))).trans (zero_add _)))
  have hv : family (SSet.const v : SSet.mapSpace K.{w}.op.op o o ⟶ _) =
      SSet.const o := by
    have := subsingleton_edge o o
    refine Eq.trans ?_ ((congrArg (fun e : Edge o o => snd _ _ ≫
      SSet.yonedaEquiv.symm e.edge) (Subsingleton.elim (vertexEdge v) (Edge.id _))).trans
        (snd_id_edge _ _))
    change _ = snd _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv _)
    rw [Equiv.symm_apply_apply, family, comp_lift_assoc, comp_const, Category.comp_id]
    congr 1
  have hc := (MapSpace.nonempty_homotopy_iff _ _).1 ⟨H⟩
  obtain ⟨σ, h₂, h₀, h₁⟩ := (MapEdge.cls_comp_cls_iff (fst _ Δ[1] ≫ SSet.const o)
    (family (𝟙 _)) (family (SSet.const v)) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) (ι₀_family _)
    (ι₁_family _) (ι₀_family _) (ι₁_family _)).1
      (by rw [MapEdge.cls_fst, Category.id_comp]; exact hc)
  rw [family_id] at h₀
  rw [hv] at h₁
  rw [comp_const] at h₂
  replace h₀ : (Δ[1] ◁ stdSimplex.δ 0) ≫ (f ▷ Δ[2]) ≫ σ = G := by
    rw [whisker_exchange_assoc, h₀, ← family, hf]
  replace h₁ : (Δ[1] ◁ stdSimplex.δ 1) ≫ (f ▷ Δ[2]) ≫ σ = SSet.const o := by
    rw [whisker_exchange_assoc, h₁, comp_const]
  replace h₂ : (Δ[1] ◁ stdSimplex.δ 2) ≫ (f ▷ Δ[2]) ≫ σ = SSet.const o := by
    rw [whisker_exchange_assoc, h₂, comp_const]
  let w₀ : (Δ[1] ⊗ Δ[2] : SSet.{w + 1}) _⦋2⦌ → Coeff.{w} :=
    pullCochain (((f ▷ Δ[2]) ≫ σ) ≫ toK.hom) cocycleSpace.gen
  have hw : coboundary w₀ = 0 := cocycleSpace.coboundary_pullCochain_gen _
  have side : ∀ (i : Fin 3) (g : Δ[1] ⊗ Δ[1] ⟶ K.{w}.op.op),
      (Δ[1] ◁ stdSimplex.δ i) ≫ (f ▷ Δ[2]) ≫ σ = g →
      ∀ p, w₀ ((Δ[1] ◁ stdSimplex.δ i).app _ p) =
        pullCochain (g ≫ toK.hom) cocycleSpace.gen p := fun i g h p =>
    congrFun (congrArg (fun k => pullCochain (k ≫ toK.hom) cocycleSpace.gen) h) p
  -- the two ends of the loop are one vertex, so the two end triangles agree
  have ends : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ f =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ f := by
    refine eq_of_family_eq ?_
    rw [family_comp, family_comp, hf]
    refine hK ?_
    rw [Category.assoc, Category.assoc]
    refine (congrArg (pullCochain _) hG).trans (Eq.trans ?_ (congrArg (pullCochain _) hG).symm)
    funext s
    refine ULift.ext _ _ ?_
    exact congrArg (· + k.down)
      ((mul_eq_zero_of_left (sub_self _) _).trans (mul_eq_zero_of_left (sub_self _) _).symm)
  let pt : ∀ {n : ℕ}, (Fin (n + 1) →o Fin 2) → (Fin (n + 1) →o Fin 3) →
      (Δ[1] ⊗ Δ[2] : SSet.{w + 1}) _⦋n⦌ :=
    fun f g => (SSet.stdSimplex.objMk f, SSet.stdSimplex.objMk g)
  let E : Fin 2 → ZMod 2 := fun i => (w₀ (pt (OrderHom.const _ i) OrderHom.id)).down
  have hE : E 0 = E 1 := by
    have h := congrArg (fun k : Δ[0] ⟶ SSet.mapSpace K.{w}.op.op o o =>
      k.app (op ⦋2⦌) ((Δ[0] : SSet.{w + 1}).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0))) ends
    refine congrArg (fun x => ((cocycleSpace.gen ((σ ≫ toK.hom).app _ x)) : Coeff.{w}).down)
      (Prod.ext ?_ rfl)
    refine Eq.trans ?_ (h.trans ?_)
    · exact congrArg (f.app _) (SSet.stdSimplex.ext _ _ fun l => rfl)
    · exact congrArg (f.app _) (SSet.stdSimplex.ext _ _ fun l => rfl)
  have face : ∀ (i : Fin 4) (a : Fin 4 →o Fin 2) (b : Fin 4 →o Fin 3)
      (a' : Fin 3 →o Fin 2) (b' : Fin 3 →o Fin 3),
      (∀ l, a (i.succAbove l) = a' l) → (∀ l, b (i.succAbove l) = b' l) →
      (Δ[1] ⊗ Δ[2] : SSet.{w + 1}).δ i (pt a b) = pt a' b' := fun i a b a' b' ha hb =>
    Prod.ext (SSet.stdSimplex.ext _ _ ha) (SSet.stdSimplex.ext _ _ hb)
  have onSide : ∀ (i : Fin 3) (g : Δ[1] ⊗ Δ[1] ⟶ K.{w}.op.op),
      (Δ[1] ◁ stdSimplex.δ i) ≫ (f ▷ Δ[2]) ≫ σ = g →
      ∀ (a : Fin 3 →o Fin 2) (b : Fin 3 →o Fin 2) (b' : Fin 3 →o Fin 3),
      (∀ l, b' l = i.succAbove (b l)) → w₀ (pt a b') = pullCochain (g ≫ toK.hom) cocycleSpace.gen
        (SSet.stdSimplex.objMk a, SSet.stdSimplex.objMk b) := fun i g h a b b' hb =>
    (congrArg w₀ (Prod.ext rfl (SSet.stdSimplex.ext _ _ hb) :
      pt a b' = (Δ[1] ◁ stdSimplex.δ i).app (op ⦋2⦌)
        (SSet.stdSimplex.objMk a, SSet.stdSimplex.objMk b))).trans (side i g h _)
  have rel : ∀ t, (w₀ ((Δ[1] ⊗ Δ[2] : SSet.{w + 1}).δ 0 t)).down -
      (w₀ ((Δ[1] ⊗ Δ[2] : SSet.{w + 1}).δ 1 t)).down +
      (w₀ ((Δ[1] ⊗ Δ[2] : SSet.{w + 1}).δ 2 t)).down -
      (w₀ ((Δ[1] ⊗ Δ[2] : SSet.{w + 1}).δ 3 t)).down = 0 := fun t => by
    rw [← coboundary_two, hw]
    rfl
  -- the three tetrahedra of the prism
  have hA := rel (pt ⟨![0, 0, 0, 1], by decide⟩ ⟨![0, 1, 2, 2], by decide⟩)
  have hB := rel (pt ⟨![0, 0, 1, 1], by decide⟩ ⟨![0, 1, 1, 2], by decide⟩)
  have hC := rel (pt ⟨![0, 1, 1, 1], by decide⟩ ⟨![0, 0, 1, 2], by decide⟩)
  rw [face 0 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![1, 2, 2], by decide⟩ (by decide) (by decide),
    face 1 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 2, 2], by decide⟩ (by decide) (by decide),
    face 2 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 1, 2], by decide⟩ (by decide) (by decide),
    face 3 _ _ (OrderHom.const _ 0) OrderHom.id (by decide) (by decide),
    onSide 0 _ h₀ _ ⟨![0, 1, 1], by decide⟩ _ (by decide), hG,
    onSide 1 _ h₁ _ ⟨![0, 1, 1], by decide⟩ _ (by decide), hconst] at hA
  rw [face 0 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![1, 1, 2], by decide⟩ (by decide) (by decide),
    face 1 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 1, 2], by decide⟩ (by decide) (by decide),
    face 2 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 1, 2], by decide⟩ (by decide) (by decide),
    face 3 _ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 1, 1], by decide⟩ (by decide) (by decide),
    onSide 0 _ h₀ _ ⟨![0, 0, 1], by decide⟩ _ (by decide), hG,
    onSide 2 _ h₂ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 1, 1], by decide⟩ (by decide),
    hconst] at hB
  rw [face 0 _ _ (OrderHom.const _ 1) OrderHom.id (by decide) (by decide),
    face 1 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 1, 2], by decide⟩ (by decide) (by decide),
    face 2 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 0, 2], by decide⟩ (by decide) (by decide),
    face 3 _ _ ⟨![0, 1, 1], by decide⟩ ⟨![0, 0, 1], by decide⟩ (by decide) (by decide),
    onSide 1 _ h₁ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 0, 2], by decide⟩ (by decide), hconst,
    onSide 2 _ h₂ _ ⟨![0, 0, 1], by decide⟩ ⟨![0, 0, 1], by decide⟩ (by decide),
    hconst] at hC
  have c₀ : ((cup.{w} + fun _ => k : (Δ[1] ⊗ Δ[1] : SSet.{w + 1}) _⦋2⦌ → Coeff.{w})
      (SSet.stdSimplex.objMk ⟨![0, 0, 1], by decide⟩,
      SSet.stdSimplex.objMk ⟨![0, 1, 1], by decide⟩)).down = k.down :=
    (congrArg (· + k.down) (mul_eq_zero_of_left (sub_self _) _)).trans (zero_add _)
  have c₁ : ((cup.{w} + fun _ => k : (Δ[1] ⊗ Δ[1] : SSet.{w + 1}) _⦋2⦌ → Coeff.{w})
      (SSet.stdSimplex.objMk ⟨![0, 1, 1], by decide⟩,
      SSet.stdSimplex.objMk ⟨![0, 0, 1], by decide⟩)).down = 1 + k.down :=
    congrArg (· + k.down) (by decide : ((1 : ZMod 2) - 0) * ((1 : ZMod 2) - 0) = 1)
  rw [c₀] at hA
  rw [c₁] at hB
  refine (one_ne_zero : (1 : ZMod 2) ≠ 0) ?_
  linear_combination hB - hA - hC - hE

end RepresentableExamples

end InfinityCat
