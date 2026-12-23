import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.PrLDuality.InvertibleExtension
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Colimits along invertible transformations of diagrams

A transformation `W : K ⊗ Δ[1] ⟶ C` of diagrams in a quasicategory has a slice, which restricts
to the slices under its two ends.  The restriction to the end `1` is a trivial fibration, and so
is the restriction to the end `0` when `W` is invertible.  So a diagram has a colimit as soon as
a diagram naturally equivalent to it has one, with the same vertex.

## Main results

* `InfinityCat.altSlice.trivialFibrations_precompOf_one`: restriction to the end `1`.
* `InfinityCat.altSlice.trivialFibrations_precompOf_zero`: restriction to the end `0`.
* `InfinityCat.IsColimitCocone.exists_of_isInvertibleTransformation`: transport of colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C : SSet.{u}}

namespace altSlice

/-- Restriction of a map to the slice along a map of the indexing simplicial sets. -/
theorem lift_precompOf {K' Z : SSet.{u}} (f : K' ⟶ K) {p : K ⟶ C} {p' : K' ⟶ C}
    (hp : f ≫ p = p') (G : (K ⊗ Z) ⊗ Δ[1] ⟶ C) (v : Z ⟶ C) (h₀ : ι₀ ≫ G = fst K Z ≫ p)
    (h₁ : ι₁ ≫ G = snd K Z ≫ v) :
    lift G v h₀ h₁ ≫ precompOf f hp = lift (((f ▷ Z) ▷ Δ[1]) ≫ G) v
      (by rw [ι₀_comp_assoc, h₀, whiskerRight_fst_assoc, hp])
      (by rw [ι₁_comp_assoc, h₁, whiskerRight_snd_assoc]) := by
  ext n z
  refine obj_ext ?_ rfl
  change ((f ▷ stdSimplex.obj n.unop) ▷ Δ[1]) ≫
      ((K ◁ (SSet.yonedaEquiv (n := n.unop)).symm z) ▷ Δ[1]) ≫ G =
    ((K' ◁ (SSet.yonedaEquiv (n := n.unop)).symm z) ▷ Δ[1]) ≫ ((f ▷ Z) ▷ Δ[1]) ≫ G
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, whisker_exchange]

variable (W : K ⊗ Δ[1] ⟶ C)

/-- A boundary problem for a restriction to an end, as a homotopy on a simplicial subset with all
the vertices: over the end `0` it is the transformation, over the end `1` the apex. -/
theorem exists_glue_transformation {B : SSet.{u}} (A : B.Subcomplex)
    (G : ((K ⊗ Δ[1]) ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ C) (v : B ⟶ C) (G₀ : ι₀ ≫ G = fst _ _ ≫ W)
    (G₁ : ι₁ ≫ G = snd _ _ ≫ A.ι ≫ v) :
    ∃ g : Δ[1] ⊗ ((A.preimage (snd K B)).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C,
      (∀ d s z, z.1.2 = endSimplex d 0 → g.app d (s, z) = W.app d (z.1.1.1, s)) ∧
      (∀ d s z, z.1.2 = endSimplex d 1 → g.app d (s, z) = v.app d z.1.1.2) ∧
      ∀ d s z (hz : z.1.1.2 ∈ A.obj d),
        g.app d (s, z) = G.app d (((z.1.1.1, s), ⟨z.1.1.2, hz⟩), z.1.2) := by
  let S : (Δ[1] ⊗ (K ⊗ B) : SSet.{u}).Subcomplex := A.preimage (snd _ _ ≫ snd K B)
  let G' : (S : SSet.{u}) ⊗ Δ[1] ⟶ C := CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ S.ι ≫ snd _ _ ≫ fst _ _)
        (fst _ _ ≫ S.ι ≫ fst _ _))
      (fst _ _ ≫ Subcomplex.lift (S.ι ≫ snd _ _ ≫ snd _ _) (by
        rintro d _ ⟨x, rfl⟩
        exact x.2)))
    (snd _ _) ≫ G
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S G'
    (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ W)
    (snd _ _ ≫ snd _ _ ≫ v)
    (by
      ext d ⟨⟨s, k, b⟩, hb⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app G₀ d)
        (((k, s), ⟨b, hb⟩) : ((K ⊗ Δ[1]) ⊗ (A : SSet.{u}) : SSet.{u}).obj d))
    (by
      ext d ⟨⟨s, k, b⟩, hb⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app G₁ d)
        (((k, s), ⟨b, hb⟩) : ((K ⊗ Δ[1]) ⊗ (A : SSet.{u}) : SSet.{u}).obj d))
  let T := (A.preimage (snd K B)).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  refine ⟨Subcomplex.lift (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ T.ι ≫ fst _ _))
      (snd _ _ ≫ T.ι ≫ snd _ _)) (by
        rintro d _ ⟨⟨s, z, hz⟩, rfl⟩
        exact (Subcomplex.mem_unionProd_iff _ _ _).2
          ((Subcomplex.mem_unionProd_iff _ _ _).1 hz)) ≫ f, ?_, ?_, ?_⟩
  · exact fun d s z h => hf₀ d _ h
  · exact fun d s z h => hf₁ d _ h
  · exact fun d s z hz => hfS d ⟨((s, z.1.1), z.1.2),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hz)⟩ hz

open HomInitial (endMap) in
/-- Restriction of the slice of a transformation to its end `i` is a trivial fibration as soon as
homotopies extend from the end `i`, over the simplicial subsets of `K ⊗ Δ[n] ⊗ Δ[1]` that come
from boundaries. -/
theorem trivialFibrations_precompOf_lift (i : Fin 2)
    (hext : ∀ (n : ℕ) (g : Δ[1] ⊗ (((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage
        (snd K Δ[n])).unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ C)
      (w : (K ⊗ Δ[n]) ⊗ Δ[1] ⟶ C) (v : Δ[n] ⟶ C),
      (∀ d s z, z.1.2 = endSimplex d 0 → g.app d (s, z) = W.app d (z.1.1.1, s)) →
      (∀ d s z, z.1.2 = endSimplex d 1 → g.app d (s, z) = v.app d z.1.1.2) →
      endMap i _ ≫ g = Subcomplex.ι _ ≫ w →
      ∃ l, Δ[1] ◁ Subcomplex.ι _ ≫ l = g ∧ endMap i _ ≫ l = w) :
    SSet.trivialFibrations (precompOf (CartesianMonoidalCategory.lift (𝟙 K)
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) : K ⟶ K ⊗ Δ[1]) (p := W) rfl) := by
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {s w} sq => ?_⟩
  obtain ⟨G, u, G₀, G₁, rfl⟩ := exists_lift_eq s
  obtain ⟨H, v, H₀, H₁, rfl⟩ := exists_lift_eq w
  have e := sq.w
  rw [lift_precompOf, comp_lift] at e
  obtain ⟨hGH, rfl⟩ := eq_of_lift_eq e
  obtain ⟨g, g₀, g₁, gA⟩ := exists_glue_transformation W ∂Δ[n] G v G₀ G₁
  have hends : ∀ (d : SimplexCategoryᵒᵖ) (j : Fin 2),
      endSimplex d j ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj d := fun d j =>
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  obtain ⟨l, hl, hle⟩ := hext n g H v g₀ g₁ (by
    ext d ⟨⟨⟨k, b⟩, t⟩, hz⟩
    obtain ht | hb := (Subcomplex.mem_unionProd_iff _ _ _).1 hz
    · obtain ⟨j, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
      obtain rfl | rfl : j = 0 ∨ j = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
      · exact (g₀ d (endSimplex d i) ⟨_, hz⟩ rfl).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app H₀ d) ((k, b) : (K ⊗ Δ[n] : SSet.{u}).obj d)).symm
      · exact (g₁ d (endSimplex d i) ⟨_, hz⟩ rfl).trans (ConcreteCategory.congr_hom
          (NatTrans.congr_app H₁ d) ((k, b) : (K ⊗ Δ[n] : SSet.{u}).obj d)).symm
    · exact (gA d (endSimplex d i) ⟨_, hz⟩ hb).trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app hGH d)
        (((k, ⟨b, hb⟩), t) : ((K ⊗ (∂Δ[n] : SSet.{u})) ⊗ Δ[1] : SSet.{u}).obj d)))
  let σ : ((K ⊗ Δ[1]) ⊗ Δ[n]) ⊗ Δ[1] ⟶ Δ[1] ⊗ ((K ⊗ Δ[n]) ⊗ Δ[1]) :=
    CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ snd _ _)
      (CartesianMonoidalCategory.lift (CartesianMonoidalCategory.lift
        (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _)) (snd _ _))
  have key : ∀ d k ε b t (hz : ((k, b), t) ∈
      (((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage (snd K Δ[n])).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
      (σ ≫ l).app d (((k, ε), b), t) = g.app d (ε, ⟨((k, b), t), hz⟩) := fun d k ε b t hz =>
    congrArg (fun φ => φ.app d (ε, ⟨((k, b), t), hz⟩)) hl
  refine ⟨⟨⟨lift (σ ≫ l) v ?_ ?_, ?_, ?_⟩⟩⟩
  · ext d ⟨⟨k, ε⟩, b⟩
    exact (key d k ε b _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d 0)))).trans
      (g₀ d ε ⟨_, _⟩ rfl)
  · ext d ⟨⟨k, ε⟩, b⟩
    exact (key d k ε b _ ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hends d 1)))).trans
      (g₁ d ε ⟨_, _⟩ rfl)
  · rw [comp_lift]
    congr 1
    ext d ⟨⟨⟨k, ε⟩, ⟨b, hb⟩⟩, t⟩
    exact (key d k ε b t ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hb))).trans
      (gA d ε ⟨_, _⟩ hb)
  · rw [lift_precompOf]
    congr 1

variable [Quasicategory C]

/-- Restriction of the slice of a transformation to its end `1` is a trivial fibration. -/
theorem trivialFibrations_precompOf_one :
    SSet.trivialFibrations (precompOf (ι₁ : K ⟶ K ⊗ Δ[1]) (p := W) rfl) := by
  refine trivialFibrations_precompOf_lift W 1 fun n g w v _ g₁ hgw =>
    exists_extension_one_of_invertible _
      (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
      g w hgw ?_
  intro m b _ hb
  have hlast : stdSimplex.asOrderHom b.2 (Fin.last _) = 1 := by
    by_contra h
    refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
    rw [show b.2 = endSimplex _ 0 from SSet.stdSimplex.ext _ _ fun j => le_antisymm
      (((stdSimplex.asOrderHom b.2).monotone (Fin.le_last j)).trans
        ((by decide : ∀ a : Fin 2, a ≠ 1 → a = 0) _ h).le) (Fin.zero_le _)]
    exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  let c : K _⦋0⦌ × (Δ[n] : SSet.{u}) _⦋0⦌ :=
    ((K ⊗ Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b.1)
  refine ⟨(Edge.InvStruct.invStructId (v.app _ c.2)).ofEq ((const_app_edge _
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm.trans
    (congrArg SSet.yonedaEquiv (?_ : (SSet.const (v.app _ c.2) : (Δ[1] : SSet.{u}) ⟶ C) = _)))⟩
  ext d s
  refine ((g₁ d s ⟨_, _⟩ (SSet.stdSimplex.ext _ _ fun _ => hlast)).trans ?_).symm
  exact NatTrans.naturality_apply v _ c.2

/-- Restriction of the slice of an invertible transformation to its end `0` is a trivial
fibration. -/
theorem trivialFibrations_precompOf_zero (hW : IsInvertibleTransformation W) :
    SSet.trivialFibrations (precompOf (ι₀ : K ⟶ K ⊗ Δ[1]) (p := W) rfl) := by
  refine trivialFibrations_precompOf_lift W 0 fun n g w v g₀ _ hgw =>
    exists_extension_zero_of_invertible _
      (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ])))
      g w hgw ?_
  intro m b _ hb
  have hfirst : stdSimplex.asOrderHom b.2 0 = 0 := by
    by_contra h
    refine hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_))
    rw [show b.2 = endSimplex _ 1 from SSet.stdSimplex.ext _ _ fun j => le_antisymm
      (Fin.le_last _) (((by decide : ∀ a : Fin 2, a ≠ 0 → a = 1) _ h).symm.le.trans
        ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le j)))]
    exact (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])
  let c : K _⦋0⦌ × (Δ[n] : SSet.{u}) _⦋0⦌ :=
    ((K ⊗ Δ[n] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b.1)
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hW c.1)
  refine ⟨I.ofEq (congrArg SSet.yonedaEquiv
    (?_ : CartesianMonoidalCategory.lift (SSet.const c.1) (𝟙 Δ[1]) ≫ W = _))⟩
  ext d s
  symm
  refine g₀ d s _ ?_
  exact SSet.stdSimplex.ext _ _ fun _ => hfirst

end altSlice

/-- **Transport of colimits along invertible transformations.**  If the target of an invertible
transformation `W` of diagrams has a colimit cocone with vertex `x`, so does its source; both are
the ends of one cocone under `W`. -/
theorem IsColimitCocone.exists_of_isInvertibleTransformation [Quasicategory C]
    {W : K ⊗ Δ[1] ⟶ C} (hW : IsInvertibleTransformation W) {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) (hp : ι₀ ≫ h = ι₁ ≫ W) :
    ∃ H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, ι₀ ≫ H = W ∧ ι₁ ≫ H = SSet.const x ∧
      (ι₁ ▷ Δ[1]) ≫ H = h ∧ IsColimitCocone ((ι₀ ▷ Δ[1]) ≫ H) x := by
  obtain ⟨hx, -⟩ := id hh
  have hT := altSlice.trivialFibrations_precompOf_one W
  have := hT (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq ({ app := fun d => ↾fun z => z.2.elim
                      naturality := fun _ _ _ => by ext z; exact z.2.elim } :
        ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ altSlice W)
      (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (altSlice.precompOf ι₁ rfl)
      (SSet.yonedaEquiv.symm (altSlice.coconeVertexOf h x hp hx)) :=
    ⟨by ext d z; exact z.2.elim⟩
  let V : (altSlice W) _⦋0⦌ := SSet.yonedaEquiv sq.lift
  have hV : (altSlice.precompOf ι₁ rfl).app _ V = altSlice.coconeVertexOf h x hp hx := by
    rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  have hG : ((ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[0]) ▷ Δ[1] ≫ V.1.1 = fst K Δ[0] ▷ Δ[1] ≫ h :=
    congrArg (fun z => z.1.1) hV
  have hv : V.1.2 = SSet.const x := congrArg (fun z => z.1.2) hV
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let j : ∀ Z : SSet.{u}, Z ⟶ Z ⊗ Δ[0] := fun Z =>
    CartesianMonoidalCategory.lift (𝟙 Z) (SSet.const o)
  have hj : ∀ {Z Z' : SSet.{u}} (f : Z ⟶ Z'), f ≫ j Z' = j Z ≫ f ▷ Δ[0] := fun f =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hjf : ∀ Z : SSet.{u}, fst Z (Δ[0] : SSet.{u}) ≫ j Z = 𝟙 _ := fun Z =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j]) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let H := (j (K ⊗ Δ[1]) ▷ Δ[1]) ≫ V.1.1
  have hH₁ : ι₁ ≫ H = SSet.const x := by
    rw [ι₁_comp_assoc, V.2.2, hv, comp_const, comp_const]
  refine ⟨H, by rw [ι₀_comp_assoc, V.2.1, lift_fst_assoc, Category.id_comp], hH₁, ?_, ?_⟩
  · rw [← comp_whiskerRight_assoc, hj, comp_whiskerRight_assoc, hG, ← comp_whiskerRight_assoc,
      lift_fst, MonoidalCategory.id_whiskerRight, Category.id_comp]
  · have h0 : ι₀ ≫ (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ H = ι₀ ≫ W := by
      rw [ι₀_comp_assoc, ι₀_comp_assoc, V.2.1, lift_fst_assoc, Category.id_comp]
    have h1 : ι₁ ≫ (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ H = SSet.const x := by
      rw [ι₁_comp_assoc, hH₁, comp_const]
    rw [isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ h0 h1]
    have e : (altSlice.precompOf ι₀ rfl).app _ V = altSlice.coconeVertexOf _ x h0 h1 := by
      refine Subtype.ext (Prod.ext ?_ hv)
      change ((ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[0]) ▷ Δ[1] ≫ V.1.1 =
        fst K Δ[0] ▷ Δ[1] ≫ (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ H
      rw [← comp_whiskerRight_assoc (g := (ι₀ : K ⟶ K ⊗ Δ[1])), ← comp_whiskerRight_assoc,
        Category.assoc, hj, reassoc_of% (hjf K)]
    rw [← e, isStronglyInitial_app_iff_of_trivialFibration
      (altSlice.trivialFibrations_precompOf_zero W hW),
      ← isStronglyInitial_app_iff_of_trivialFibration hT, hV]
    exact (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).1 hh

end InfinityCat
