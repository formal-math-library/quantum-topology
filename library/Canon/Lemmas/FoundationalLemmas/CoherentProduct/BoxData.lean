import Canon.Lemmas.FoundationalLemmas.CoherentProduct.LastVertex
import Canon.Lemmas.FoundationalLemmas.CoherentProduct.TopBox
import Canon.Lemmas.InfinityCat.CoherentExtension

/-!
# The boundary data of a horn at its last vertex

A partial diagram on the chains that avoid some element other than the greatest element `t`
prescribes a map on the boundary of the cube of chains from the least element `z` to the element
`o` below `t` and one on the box of the cube of chains from `z` to `t`; extensions of these two
maps give a coherent diagram.

## Main results

* `FoundationalLemmas.CoherentNerve.exists_boundaryMaps`
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet OrderDual
open CoherentNerve

namespace FoundationalLemmas.CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]

/-- Chains read in the opposite order, as a map of simplicial sets. -/
def revMap (a b : J) : Chains a b ⟶ Chains (toDual b) (toDual a) where
  app d := ↾fun s => Chains.rev s
  naturality d d' θ := by
    ext s
    rfl

variable {z o t : J} (hzo : z < o) (hcov : ∀ x, x < t → x ≤ o) (hot : o < t) {obj : J → C}
  (P : HornDiagram t obj)

include hzo hot in
/-- A partial diagram gives a map on the box of the cube of chains from `z` to `t`, with its values
on the chains that avoid some element and the composites of its values on the chains through an
element strictly between `z` and `o`. -/
theorem exists_topBoxMap :
    ∃ g : (topBox z o t : SSet.{v}) ⟶ sHom (obj z) (obj t),
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (hs : s ∈ (topBox z o t).obj d) (c : J)
        (hc : c ≠ t) (h : s ∈ (Chains.avoid c z t).obj d),
        g.app d ⟨s, hs⟩ = P.app z t d s c hc h) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hze : z < e) (heo : e < o) (s : (Chains z e).obj d)
        (u : (Chains e t).obj d) (hs : Chains.comp s u ∈ (topBox z o t).obj d),
        g.app d ⟨_, hs⟩ = sComp (P.app z e d s o hot.ne (Chains.mem_avoid_of_lt heo s))
          (P.app e t d u z (hzo.trans hot).ne (Chains.mem_avoid_of_gt hze u)) := by
  obtain ⟨g, hg₁, hg₂⟩ := P.opposite.exists_boxMap (w := toDual t) (z := toDual t)
    (o := toDual o) (t := toDual z) hot.ne (hzo.trans hot).ne hot.le
    (Chains.box (toDual t) (toDual o) (toDual z))
    (fun d s hs => hs.imp (fun ⟨c, hc, _, h⟩ => ⟨c, hc.ne', h⟩) id)
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), s ∈ (topBox z o t).obj d →
      Chains.rev s ∈ (Chains.box (toDual t) (toDual o) (toDual z)).obj d := by
    rintro d s (⟨c, h₁, h₂, h⟩ | ⟨c, h₁, h₂, h⟩)
    · exact Or.inl ⟨toDual c, h₂, h₁, fun i hi => h i hi⟩
    · exact Or.inr ⟨toDual c, h₂, h₁, fun i => h i⟩
  refine ⟨Subcomplex.lift ((topBox z o t).ι ≫ revMap z t) (by
      rintro d _ ⟨s, rfl⟩
      exact hmem d s.1 s.2) ≫ g,
    fun d s hs c hc h => (hg₁ d (Chains.rev s) (hmem d s hs) (toDual c) hc h).trans
      (P.app_congr' (Chains.unrev_rev s) _ _ hc hc _ h),
    fun d e hze heo s u hs => ?_⟩
  refine (hg₂ d _ (hmem d _ hs) (toDual e) heo hze
    (fun i => Or.inl (s.obj i).right)).trans ?_
  rw [Chains.rev_comp]
  refine (HornDiagram.throughApp_comp P.opposite _ _ _ _ heo hze (Chains.rev u)
    (Chains.rev s)).trans ?_
  refine (sComp_op (C := C) _ _).trans ?_
  exact congrArg₂ sComp (P.app_congr' (Chains.unrev_rev s) _ _ _ _ _ _)
    (P.app_congr' (Chains.unrev_rev u) _ _ _ _ _ _)

variable {D : Type w} [Category D] (G : C ⥤ D)
  (T : ∀ a b : J, a ≤ b → (G.obj (obj a) ⟶ G.obj (obj b)))
  (hT : ∀ (a c b : J) (h₁ : a ≤ c) (h₂ : c ≤ b), T a c h₁ ≫ T c b h₂ = T a b (h₁.trans h₂))
  (hP : ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J)
    (hc : c ≠ t) (h : s ∈ (Chains.avoid c a b).obj d), Over G (T a b hab) (P.app a b d s c hc h))
  {Z X Y : C} (hZ : obj z = Z) (hX : obj o = X) (hY : obj t = Y) (β : G.obj Z ⟶ G.obj X)
  (hβ : (⟨_, _, T z o hzo.le⟩ : Σ A B : D, A ⟶ B) = ⟨_, _, β⟩) (f : X ⟶ Y)
  (hf : (⟨obj o, obj t, (homEquiv' _ _).symm (P.app o t (op ⦋0⦌)
    (Chains.edge o t hot.le (op ⦋0⦌)) z (hzo.trans hot).ne (Chains.mem_avoid_of_gt hzo _))⟩ :
      Σ A B : C, A ⟶ B) = ⟨X, Y, f⟩)
  (hz : ∀ x, z ≤ x) (ht : ∀ x, x ≤ t)

include hcov hT hP hZ hX hY hβ hf hz ht

/-- Let a partial diagram lie over a compatible family of morphisms, with the value `β` from `z` to
`o`, and have the morphism `f` from `o` to `t`.  It gives maps `a` on the boundary of the cube from
`z` to `o` and `g` on the box of the cube from `z` to `t`, agreeing after composition with `f`, and
any extensions of them over the family, agreeing likewise, give a coherent diagram over the
family. -/
theorem exists_boundaryMaps :
    ∃ (a : (cubeBoundary z o : SSet.{v}) ⟶ sHom Z X)
      (g : (topBox z o t : SSet.{v}) ⟶ sHom Z Y),
      (∀ d s, Over G β (a.app d s)) ∧ (∀ d s, Over G (β ≫ G.map f) (g.app d s)) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d) (hs : s ∈ (cubeBoundary z o).obj d)
        (hs' : Chains.comp s (Chains.edge o t hot.le d) ∈ (topBox z o t).obj d),
        g.app d ⟨_, hs'⟩ = sComp (a.app d ⟨s, hs⟩) (constSimplex f d)) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d) (hs : s ∈ (cubeBoundary z o).obj d)
        (c : J) (hc : c ≠ t) (h : s ∈ (Chains.avoid c z o).obj d),
        (⟨Z, X, a.app d ⟨s, hs⟩⟩ : Σ A B : C, (sHom A B).obj d) =
          ⟨obj z, obj o, P.app z o d s c hc h⟩) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (e : J) (hze : z < e) (heo : e < o) (s : (Chains z e).obj d)
        (u : (Chains e o).obj d) (hs : Chains.comp s u ∈ (cubeBoundary z o).obj d),
        (⟨Z, X, a.app d ⟨_, hs⟩⟩ : Σ A B : C, (sHom A B).obj d) =
          ⟨obj z, obj o, sComp (P.app z e d s o hot.ne (Chains.mem_avoid_of_lt heo s))
            (P.app e o d u z (hzo.trans hot).ne (Chains.mem_avoid_of_gt hze u))⟩) ∧
      ∀ (φ : Chains z o ⟶ sHom Z X) (ψ : Chains z t ⟶ sHom Z Y),
        (∀ d s (hs : s ∈ (cubeBoundary z o).obj d), φ.app d s = a.app d ⟨s, hs⟩) →
        (∀ d s, Over G β (φ.app d s)) →
        (∀ d s (hs : s ∈ (topBox z o t).obj d), ψ.app d s = g.app d ⟨s, hs⟩) →
        (∀ d s, Over G (β ≫ G.map f) (ψ.app d s)) →
        (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d),
          ψ.app d (Chains.comp s (Chains.edge o t hot.le d)) =
            sComp (φ.app d s) (constSimplex f d)) →
        ∃ F : Diagram obj, F.Extends P ∧
          (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z o).obj d),
            (⟨obj z, obj o, F.app z o d s⟩ : Σ A B : C, (sHom A B).obj d) =
              ⟨Z, X, φ.app d s⟩) ∧
          ∀ (a b : J) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
            Over G (T a b hab) (F.app a b d s) := by
  subst hZ hX hY
  obtain rfl : T z o hzo.le = β := hom_eq_of_sigma_mk_eq hβ
  obtain rfl : (homEquiv' _ _).symm (P.app o t (op ⦋0⦌) (Chains.edge o t hot.le (op ⦋0⦌)) z
      (hzo.trans hot).ne (Chains.mem_avoid_of_gt hzo _)) = f := hom_eq_of_sigma_mk_eq hf
  have hzt : z ≠ t := (hzo.trans hot).ne
  have hot' : o ≠ t := hot.ne
  have hE : ∀ d : SimplexCategoryᵒᵖ, constSimplex ((homEquiv' (obj o) (obj t)).symm
      (P.app o t (op ⦋0⦌) (Chains.edge o t hot.le _) z hzt (Chains.mem_avoid_of_gt hzo _))) d =
      P.app o t d (Chains.edge o t hot.le d) z hzt (Chains.mem_avoid_of_gt hzo _) := by
    intro d
    unfold constSimplex
    rw [Equiv.apply_symm_apply]
    exact (P.app_map o t _ _ z hzt _).symm
  have hGf : T z o hzo.le ≫ G.map ((homEquiv' _ _).symm (P.app o t (op ⦋0⦌)
      (Chains.edge o t hot.le (op ⦋0⦌)) z hzt (Chains.mem_avoid_of_gt hzo _))) =
        T z t (hzo.trans hot).le := by
    rw [(over_zero_iff G _ _).1 (hP o t hot.le _ _ z hzt _), hT]
  rw [hGf]
  obtain ⟨g, hg₁, hg₂⟩ := exists_topBoxMap hzo hot P
  obtain ⟨a, ha₁, ha₂⟩ := P.exists_boxMap (z := z) (o := z) (t := o) hzt hot' le_rfl
    (cubeBoundary z o) fun d s ⟨c, h₁, h₂, h⟩ =>
      h.imp (fun h => ⟨c, (h₂.trans hot).ne, h⟩) fun h => ⟨c, h₁, h₂, h⟩
  have ha₂' : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hze : z < e) (heo : e < o)
      (s : (Chains z e).obj d) (u : (Chains e o).obj d)
      (hs : Chains.comp s u ∈ (cubeBoundary z o).obj d),
      a.app d ⟨_, hs⟩ = sComp (P.app z e d s o hot' (Chains.mem_avoid_of_lt heo s))
        (P.app e o d u z hzt (Chains.mem_avoid_of_gt hze u)) := fun d e hze heo s u hs =>
    (ha₂ d _ hs e hze heo (Chains.comp_mem_through s u)).trans
      (HornDiagram.throughApp_comp P _ _ _ _ _ _ s u)
  refine ⟨a, g, ?_, ?_, ?_, fun d s hs c hc h => by rw [ha₁ d s hs c hc h],
    fun d e hze heo s u hs => by rw [ha₂' d e hze heo s u hs], ?_⟩
  · rintro d ⟨s, hs⟩
    rcases id hs with ⟨c, h₁, h₂, h | h⟩
    · rw [ha₁ d s hs c (h₂.trans hot).ne h]
      exact hP z o hzo.le d s c _ h
    · obtain ⟨s₁, s₂, rfl⟩ : ∃ s₁ s₂, Chains.comp (c := c) s₁ s₂ = s :=
        ⟨_, _, Chains.comp_cutLeft_cutRight h₁.le h₂.le s h⟩
      rw [ha₂' d c h₁ h₂ s₁ s₂ hs, ← hT z c o h₁.le h₂.le]
      exact (hP z c h₁.le d s₁ o hot' _).sComp (hP c o h₂.le d s₂ z hzt _)
  · rintro d ⟨s, hs⟩
    rcases id hs with ⟨c, h₁, h₂, h⟩ | ⟨c, h₁, h₂, h⟩
    · rw [hg₁ d s hs c h₂.ne h]
      exact hP z t _ d s c _ h
    · obtain ⟨s₁, s₂, rfl⟩ : ∃ s₁ s₂, Chains.comp (c := c) s₁ s₂ = s :=
        ⟨_, _, Chains.comp_cutLeft_cutRight h₁.le (h₂.trans hot).le s h⟩
      rw [hg₂ d c h₁ h₂ s₁ s₂ hs, ← hT z c t h₁.le (h₂.trans hot).le]
      exact (hP z c h₁.le d s₁ o hot' _).sComp (hP c t (h₂.trans hot).le d s₂ z hzt _)
  · intro d s hs hs'
    rw [hE]
    rcases id hs with ⟨c, h₁, h₂, h | h⟩
    · have hct : c ≠ t := (h₂.trans hot).ne
      rw [hg₁ d _ hs' c hct (Chains.comp_mem_avoid h
          (fun i hi => hi.elim h₂.ne hct)), ha₁ d s hs c hct h]
      exact P.app_comp' _ _ c c z hct hct hzt _ _ _
    · obtain ⟨s₁, s₂, rfl⟩ : ∃ s₁ s₂, Chains.comp (c := c) s₁ s₂ = s :=
        ⟨_, _, Chains.comp_cutLeft_cutRight h₁.le h₂.le s h⟩
      have hs'' : Chains.comp s₁ (Chains.comp s₂ (Chains.edge o t hot.le d)) ∈
          (topBox z o t).obj d := Chains.comp_assoc s₁ s₂ (Chains.edge o t hot.le d) ▸ hs'
      rw [show (⟨_, hs'⟩ : (topBox z o t : SSet.{v}).obj d) = ⟨_, hs''⟩ from
        Subtype.ext (Chains.comp_assoc _ _ _), hg₂ d c h₁ h₂ s₁ _ hs'', ha₂' d c h₁ h₂ s₁ s₂ hs,
        P.app_comp' s₂ _ z z z hzt hzt hzt _ (Chains.mem_avoid_of_gt h₁ s₂)
          (Chains.mem_avoid_of_gt hzo _), sComp_assoc]
  · intro φ ψ hφ hφo hψ hψo hψe
    obtain ⟨F, hF, hFφ, hFT⟩ := exists_diagram_of_lastMaps hz hzo hcov hot ht P φ ψ
      (fun d s c hc h => by
        have hcne := Chains.ne_of_mem_avoid h
        have hs : s ∈ (cubeBoundary z o).obj d := ⟨c, lt_of_le_of_ne (hz c) hcne.1,
          lt_of_le_of_ne (hcov c (lt_of_le_of_ne (ht c) hc)) hcne.2.symm, Or.inl h⟩
        rw [hφ d s hs, ha₁ d s hs c hc h])
      (fun d e hze heo s u => by
        have hs : Chains.comp s u ∈ (cubeBoundary z o).obj d :=
          ⟨e, hze, heo, Or.inr (Chains.comp_mem_through s u)⟩
        rw [hφ d _ hs, ha₂' d e hze heo s u hs])
      (fun d s c hc h => by
        have hcne := Chains.ne_of_mem_avoid h
        have hs : s ∈ (topBox z o t).obj d :=
          Or.inl ⟨c, lt_of_le_of_ne (hz c) hcne.1, lt_of_le_of_ne (ht c) hc, h⟩
        rw [hψ d s hs, hg₁ d s hs c hc h])
      (fun d e hze heo s u => by
        have hs : Chains.comp s u ∈ (topBox z o t).obj d :=
          Or.inr ⟨e, hze, heo, Chains.comp_mem_through s u⟩
        rw [hψ d _ hs, hg₂ d e hze heo s u hs])
      (fun d s => by rw [hψe, hE]) G T hP hφo hψo
    exact ⟨F, hF, fun d s => by rw [hFφ], hFT⟩

end FoundationalLemmas.CoherentNerve
