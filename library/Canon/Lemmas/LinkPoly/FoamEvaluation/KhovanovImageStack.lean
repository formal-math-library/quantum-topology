/-
The thin triangles of stacked foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImageColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovRegroup
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackHeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.ThickFacetSign

/-!
# The thin triangles of stacked foams

The foam of Khovanov that a stack of two `gl₃` foams becomes is the stack of those that the two
become, up to the names of the triangles.

## Main results

* `GlFoam.FoamBetween.thinVertex_stackThin`: the triangles.
* `GlFoam.FoamBetween.value_stackThin`: the values.
* `GlFoam.FoamBetween.IsThinLocal.stack`: the laws of the thin facets pass to a stack.
* `GlFoam.FoamBetween.eulerChar_fullPart_stack`: the facets of thickness three.
* `GlFoam.FoamBetween.numerator_stack_eq_aeval`: the decorations.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation

variable {T T' : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}
  {vertex' : Fin T' → Fin 3 → (ℝ × ℝ) × ℝ} {e : Fin T ≃ Fin T'}

/-- Triangles under other names. -/
theorem isRenamed_of_vertex_eq (h : ∀ t, vertex' (e t) = vertex t) :
    IsRenamed vertex vertex' e id where
  injective := Function.injective_id
  vertex_eq t k := congrFun (h t) k
  order_iff s s' s'' _ _ _ := by
    simp only [SideOrder, inward, tail, head, renameSide, Equiv.prodCongr_apply, Prod.map, h,
      Equiv.refl_apply]

/-- The value of a closed foam does not depend on the names of the triangles and the places of
their vertices. -/
theorem IsRenamed.value_eq {φ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ} (h : IsRenamed vertex vertex' e φ)
    (hv : IsComplex vertex) (hv' : IsComplex vertex') (hc : ∀ s, ¬ IsBoundary vertex s)
    {dots : Fin T → ℕ} {dots' : Fin T' → ℕ} (hd : ∀ t, dots' (e t) = dots t) :
    value vertex' dots' = value vertex dots := by
  have hc' : ∀ s, ¬ IsBoundary vertex' s := fun s => by
    obtain ⟨s, rfl⟩ := (renameSide e).surjective s
    unfold IsBoundary
    rw [h.card_sidesAlong]
    exact hc s
  obtain ⟨p, hp, hp'⟩ := exists_constantCoeff_eq_value hv hc dots
  obtain ⟨q, hq, hq'⟩ := exists_constantCoeff_eq_value hv' hc' dots'
  rw [← hp', ← hq']
  refine congrArg _ (IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin 3) ℤ)) ?_)
  rw [hp, hq, h.colourSum_eq hd]

end KhovanovFoam

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- The thin triangles of two foams as those of the stack. -/
noncomputable def stackThinTriangle :
    {t // F.toFoam.thinSign t ≠ 0} ⊕ {t // G.toFoam.thinSign t ≠ 0} ≃
      {t // (F.stack G).toFoam.thinSign t ≠ 0} :=
  Equiv.ofBijective (Sum.elim
    (fun t => ⟨Fin.castAdd G.numTriangles t.1, by rw [thinSign_stack_castAdd]; exact t.2⟩)
    fun t => ⟨Fin.natAdd F.numTriangles t.1, by rw [thinSign_stack_natAdd]; exact t.2⟩) <| by
    refine ⟨Function.Injective.sumElim (fun t t' h => ?_) (fun t t' h => ?_) fun t t' h => ?_, ?_⟩
    · exact Subtype.ext (Fin.castAdd_injective _ _ (congrArg Subtype.val h))
    · exact Subtype.ext (Fin.natAdd_injective _ _ (congrArg Subtype.val h))
    · have := congrArg (fun t => (t.1 : ℕ)) h
      have := t.1.isLt
      simp at *
      omega
    · rintro ⟨t, h⟩
      obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ : (∃ u, t = Fin.castAdd G.numTriangles u) ∨
          ∃ u, t = Fin.natAdd F.numTriangles u := by
        refine Fin.addCases (motive := fun t => (∃ u, t = Fin.castAdd G.numTriangles u) ∨
          ∃ u, t = Fin.natAdd F.numTriangles u) (fun u => .inl ⟨u, rfl⟩) (fun u => .inr ⟨u, rfl⟩) t
      · exact ⟨.inl ⟨u, by rwa [thinSign_stack_castAdd] at h⟩, rfl⟩
      · exact ⟨.inr ⟨u, by rwa [thinSign_stack_natAdd] at h⟩, rfl⟩

variable {T T' : ℕ} (e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0})
  (e' : Fin T' ≃ {t // G.toFoam.thinSign t ≠ 0})

/-- The thin triangles of two stacked foams, those of the lower foam first. -/
noncomputable def stackThin : Fin (T + T') ≃ {t // (F.stack G).toFoam.thinSign t ≠ 0} :=
  finSumFinEquiv.symm.trans ((e.sumCongr e').trans (F.stackThinTriangle G))

theorem stackThin_castAdd (t : Fin T) :
    (stackThin F G e e' (Fin.castAdd T' t)).1 = Fin.castAdd G.numTriangles (e t).1 := by
  rw [stackThin, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem stackThin_natAdd (t : Fin T') :
    (stackThin F G e e' (Fin.natAdd T t)).1 = Fin.natAdd F.numTriangles (e' t).1 := by
  rw [stackThin, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- **The thin triangles of a stack** are those of the two foams, stacked. -/
theorem thinVertex_stackThin : (F.stack G).toFoam.thinVertex (stackThin F G e e') =
    Fin.append (fun t k => lowerHalf (F.toFoam.thinVertex e t k))
      fun t k => upperHalf (G.toFoam.thinVertex e' t k) := by
  funext t k
  induction t using Fin.addCases with
  | left t =>
    rw [Fin.append_left, Foam.thinVertex, Foam.IsUnitCycle.orientedVertex, stackThin_castAdd,
      thinSign_stack_castAdd]
    exact congrFun (Fin.append_left (fun t k => lowerHalf (F.vertex t k))
      (fun t k => upperHalf (G.vertex t k)) (e t).1) _
  | right t =>
    rw [Fin.append_right, Foam.thinVertex, Foam.IsUnitCycle.orientedVertex, stackThin_natAdd,
      thinSign_stack_natAdd]
    exact congrFun (Fin.append_right (fun t k => lowerHalf (F.vertex t k))
      (fun t k => upperHalf (G.vertex t k)) (e' t).1) _

/-- The laws of the thin facets hold when the thin triangles are a foam of Khovanov. -/
theorem isThinLocal_of_isComplex {F : FoamBetween Γ₀ Γ₁} (h3 : ∀ f, F.thickness f ≤ 3)
    {e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0}}
    (h : KhovanovFoam.IsComplex (F.toFoam.thinVertex e)) : F.IsThinLocal where
  connected v _ _ := by
    choose σ hσ using Foam.exists_perm_thinVertex e
    have hv : ∀ t k, F.toFoam.thinVertex e t k = F.vertex (e t).1 (σ t k) := fun t k =>
      congrFun (hσ t) k
    let f : Fin T × Fin 3 → {t // F.toFoam.thinSign t ≠ 0} × Fin 3 := fun x => (e x.1, σ x.1 x.2)
    have hmap : ∀ {x y}, Relation.EqvGen (CornerAdj (F.toFoam.thinVertex e)) x y →
        Relation.EqvGen (CornerAdj fun t : {t // F.toFoam.thinSign t ≠ 0} => F.vertex t)
          (f x) (f y) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        rw [cornerAdj_iff] at hxy
        obtain ⟨h₁, i, j, hi, hj, h₂⟩ := hxy
        exact .rel _ _ (cornerAdj_iff.2 ⟨(hv _ _).symm.trans (h₁.trans (hv _ _)), σ x.1 i,
          σ y.1 j, (σ x.1).injective.ne hi, (σ y.1).injective.ne hj,
          (hv _ _).symm.trans (h₂.trans (hv _ _))⟩)
      | refl x => exact .refl _
      | symm x y _ ih => exact ih.symm _ _
      | trans x y z _ _ h₁ h₂ => exact h₁.trans _ _ _ h₂
    intro a b ha hb
    have hf : ∀ x, f (e.symm x.1, (σ (e.symm x.1)).symm x.2) = x := by
      rintro ⟨t, k⟩
      simp [f]
    rw [← hf a, ← hf b]
    refine hmap (h.link_connected _ _ ((hv _ _).trans (Eq.trans ?_ (hv _ _).symm)))
    simpa using ha.trans hb.symm
  unique s s' b hs hs' he := by
    obtain ⟨x, rfl⟩ := Foam.exists_thinSide e (s := s) (by have := hs.2.1; omega)
    obtain ⟨x', rfl⟩ := Foam.exists_thinSide e (s := s') (by have := hs'.2.1; omega)
    have hx := (Foam.isBinding_thinVertex_iff e h3 x).2 ⟨_, hs, rfl⟩
    have hx' := (Foam.isBinding_thinVertex_iff e h3 x').2 ⟨_, hs', rfl⟩
    have hdir : ∀ {x}, F.toFoam.IsThinBinding (Foam.thinSide e x) →
        tail (F.toFoam.thinVertex e) x = head F.vertex (Foam.thinSide e x) ∧
          head (F.toFoam.thinVertex e) x = tail F.vertex (Foam.thinSide e x) := fun {x} hs => by
      rw [(Foam.ends_thinVertex e x).1, (Foam.ends_thinVertex e x).2]
      simp [Foam.dirTail, Foam.dirHead, hs.2.1]
    have hedge : edge (F.toFoam.thinVertex e) x' = edge (F.toFoam.thinVertex e) x := by
      cases b
      · have ht : tail (F.toFoam.thinVertex e) x' = tail (F.toFoam.thinVertex e) x :=
          (hdir hs').1.trans (he.symm.trans (hdir hs).1.symm)
        exact congrArg₂ (fun v w => s(v, w)) ht (h.singular_out _ _ hx' hx ht)
      · have ht : head (F.toFoam.thinVertex e) x' = head (F.toFoam.thinVertex e) x :=
          (hdir hs').2.trans (he.symm.trans (hdir hs).2.symm)
        exact congrArg₂ (fun v w => s(v, w)) (h.singular_in _ _ hx' hx ht) ht
    rw [Foam.edge_thinVertex, Foam.edge_thinVertex] at hedge
    exact (Foam.existsUnique_thick hs.1.1).unique ⟨hs.1, rfl⟩ ⟨hs'.1, hedge⟩

/-- The thickness of a stack is at most that of the two foams. -/
theorem thickness_stack_le {n : ℕ} (hF : ∀ f, F.thickness f ≤ n) (hG : ∀ f, G.thickness f ≤ n) (f) :
    (F.stack G).thickness f ≤ n := by
  induction f using Quot.ind with
  | _ t =>
    induction t using Fin.addCases with
    | left t => exact (F.stackLabel_lowerSide G (t, 0)).trans_le (hF _)
    | right t => exact (F.stackLabel_upperSide G (t, 0)).trans_le (hG _)

variable {F G}

/-- The laws of the thin facets pass to a stack. -/
theorem IsThinLocal.stack (hF : F.IsThinLocal) (hG : G.IsThinLocal) (hF3 : ∀ f, F.thickness f ≤ 3)
    (hG3 : ∀ f, G.thickness f ≤ 3) (h₀ : Γ₀.IsGl 2) (h₁ : Γ₁.IsGl 2) (h₂ : Γ₂.IsGl 2) :
    (F.stack G).IsThinLocal := by
  refine isThinLocal_of_isComplex (thickness_stack_le F G hF3 hG3) (e := F.stackThin G
    (Fintype.equivFin {t // F.toFoam.thinSign t ≠ 0}).symm
    (Fintype.equivFin {t // G.toFoam.thinSign t ≠ 0}).symm) ?_
  rw [thinVertex_stackThin]
  exact ((F.thinFoam hF hF3 h₀ h₁ 0).stack (G.thinFoam hG hG3 h₁ h₂ 0)).isComplex

/-- The value of the foam that a closed `gl₃` foam becomes does not depend on the numbering of its
thin triangles. -/
theorem value_thinVertex_congr {H : FoamBetween Γ₀ Γ₁} (h : H.IsThinLocal)
    (h3 : ∀ f, H.thickness f ≤ 3) (hc : H.toFoam.IsClosed)
    (e : Fin T ≃ {t // H.toFoam.thinSign t ≠ 0}) (e' : Fin T' ≃ {t // H.toFoam.thinSign t ≠ 0})
    (dots : Fin H.numTriangles → ℕ) :
    KhovanovFoam.value (H.toFoam.thinVertex e') (fun t => dots (e' t).1) =
      KhovanovFoam.value (H.toFoam.thinVertex e) fun t => dots (e t).1 := by
  have hv : ∀ t, H.toFoam.thinVertex e' (e.trans e'.symm t) = H.toFoam.thinVertex e t := fun t => by
    funext k
    simp [Foam.thinVertex]
  refine (KhovanovFoam.isRenamed_of_vertex_eq hv).value_eq (h.isComplex e h3) (h.isComplex e' h3)
    (fun s hs => ?_) fun t => by simp
  rcases Foam.thinVertex_cases e h3 s with ⟨h', -⟩ | ⟨-, h', -⟩ | ⟨-, h', -⟩
  · exact hc _ h'
  · unfold Triangulation.IsRegular IsBoundary at *
    omega
  · unfold IsBinding IsBoundary at *
    omega

/-- **The value of two stacked foams** of Khovanov that come from `gl₃` foams is that of the foam
that the stack of these becomes. -/
theorem value_stackThin {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) (h : (F.stack G).IsThinLocal)
    (h3 : ∀ f, (F.stack G).thickness f ≤ 3) (e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0})
    (e' : Fin T' ≃ {t // G.toFoam.thinSign t ≠ 0}) {n : ℕ}
    (e'' : Fin n ≃ {t // (F.stack G).toFoam.thinSign t ≠ 0}) (m : Fin F.numTriangles → ℕ)
    (m' : Fin G.numTriangles → ℕ) :
    KhovanovFoam.value (Fin.append (fun t k => lowerHalf (F.toFoam.thinVertex e t k))
        fun t k => upperHalf (G.toFoam.thinVertex e' t k))
        (Fin.append (fun t => m (e t).1) fun t => m' (e' t).1) =
      KhovanovFoam.value ((F.stack G).toFoam.thinVertex e'')
        fun t => (Fin.append m m' : Fin (F.numTriangles + G.numTriangles) → ℕ) (e'' t).1 := by
  rw [← value_thinVertex_congr h h3 (isClosed_stack F G) e'' (F.stackThin G e e')
    (Fin.append m m'), thinVertex_stackThin]
  refine congrArg _ (funext fun t => ?_)
  induction t using Fin.addCases with
  | left t => rw [stackThin_castAdd, Fin.append_left, Fin.append_left]
  | right t => rw [stackThin_natAdd, Fin.append_right, Fin.append_right]

variable (F G) in
/-- The Euler characteristic of the facets of thickness three of a stack, when the web between the
two foams has no segment of this thickness. -/
theorem eulerChar_fullPart_stack (h : Γ₁.IsGl 2) :
    eulerChar (F.stack G).vertex (Colouring.fullPart (F := (F.stack G).toFoam)) =
      eulerChar F.vertex (Colouring.fullPart (F := F.toFoam)) +
        eulerChar G.vertex (Colouring.fullPart (F := G.toFoam)) := by
  have hm : ∀ e, (F.topSide e).1 ∉ Colouring.fullPart (F := F.toFoam) := fun e he => by
    have h₁ := (F.topSide_spec e).2.2
    have h₂ := (Finset.mem_filter.1 he).2
    have h₃ := h e
    omega
  have key := F.eulerChar_stack_parts G (Colouring.fullPart (F := F.toFoam))
    (Colouring.fullPart (F := G.toFoam)) (fun t t' e ht => by
      simpa [Colouring.fullPart, e] using ht) fun e he => absurd he (hm e)
  rw [Finset.filter_false_of_mem fun e _ => hm e, PlaneWeb.eulerOf, Finset.image_empty,
    Finset.image_empty, Finset.card_empty, Finset.empty_union, Finset.card_empty, sub_self,
    sub_zero] at key
  have hS : ∀ t : Fin (F.numTriangles + G.numTriangles),
      (F.stack G).thickness ((F.stack G).toFoam.facet t) = 3 ↔
        t ∈ (Colouring.fullPart (F := F.toFoam)).map (Fin.castAddEmb G.numTriangles) ∪
          (Colouring.fullPart (F := G.toFoam)).map (Fin.natAddEmb F.numTriangles) := by
    have hne : ∀ (t : Fin F.numTriangles) (u : Fin G.numTriangles),
        Fin.castAddEmb G.numTriangles t ≠ Fin.natAddEmb F.numTriangles u := fun t u h => by
      have := congrArg Fin.val h
      have := t.isLt
      simp at *
      omega
    intro t
    rw [Finset.mem_union]
    induction t using Fin.addCases with
    | left t =>
      refine (Eq.congr_left (F.stackLabel_lowerSide G (t, 0))).trans
        (Iff.trans ?_ (or_iff_left fun h => ?_).symm)
      · exact Iff.trans (by simp [Colouring.fullPart]) (Finset.mem_map' _).symm
      · obtain ⟨u, -, hu⟩ := Finset.mem_map.1 h
        exact hne _ _ hu.symm
    | right t =>
      refine (Eq.congr_left (F.stackLabel_upperSide G (t, 0))).trans
        (Iff.trans ?_ (or_iff_right fun h => ?_).symm)
      · exact Iff.trans (by simp [Colouring.fullPart]) (Finset.mem_map' _).symm
      · obtain ⟨u, -, hu⟩ := Finset.mem_map.1 h
        exact hne _ _ hu
  exact (congrArg (eulerChar (F.stackVertex G)) (Finset.ext fun t =>
    (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).trans (hS t))).trans key

open MvPolynomial in
/-- The decorations of a stack as dots: those of the two foams together. -/
theorem numerator_stack_eq_aeval (e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0})
    (e' : Fin T' ≃ {t // G.toFoam.thinSign t ≠ 0}) {P : MvPolynomial (Fin T) (SymPoly 3 ℤ)}
    {Q : MvPolynomial (Fin T') (SymPoly 3 ℤ)}
    (hP : ∀ c : Colouring 3 F.toFoam, F.numerator c = aeval (fun t => X (c.thinColour (e t))) P)
    (hQ : ∀ c : Colouring 3 G.toFoam, G.numerator c = aeval (fun t => X (c.thinColour (e' t))) Q)
    (c : Colouring 3 (F.stack G).toFoam) :
    (F.stack G).numerator c = aeval (fun t => X (c.thinColour (F.stackThin G e e' t)))
      (rename (Fin.castAdd T') P * rename (Fin.natAdd T) Q) := by
  rw [numerator_stack, hP, hQ, map_mul, aeval_rename, aeval_rename]
  refine congrArg₂ (fun p q => aeval p P * aeval q Q) (funext fun t => ?_) (funext fun t => ?_)
  · rw [Function.comp_apply, stackThin_castAdd]
    rfl
  · rw [Function.comp_apply, stackThin_natAdd]
    rfl

end FoamBetween

end GlFoam
