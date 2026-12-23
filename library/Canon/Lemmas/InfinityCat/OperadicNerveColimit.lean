/-
Colimits, over the part of a simplicial subset over an object, of the truth values of an
invariant of an operadic nerve.
-/
import Canon.InfinityCat.Colimit
import Canon.InfinityCat.OverSlice
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OverSliceCocone
import Canon.Lemmas.InfinityCat.TruthValues

/-!
# Colimits of invariants over the part of an operadic nerve over an object

## Main results

* `InfinityCat.altSliceOver.exists_edge_of_vertex`, `…exists_vertex_of_edge`: the vertices of
  the fat slice over a vertex `x` are the edges that end at `x`.
* `InfinityCat.OperadicNerve.exists_isColimitCocone_comp_ofInvariant_iff`: the colimits of the
  diagrams of truth values that an invariant of an operadic nerve makes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace altSliceOver

variable {W : SSet.{u}}

/-- Every vertex of the fat slice over a vertex `x` gives an edge that ends at `x` and starts
at the projection of the vertex. -/
theorem exists_edge_of_vertex (x : W _⦋0⦌) (s : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌) :
    ∃ e : W _⦋1⦌, W.δ 1 e = (forget (yonedaEquiv.symm x)).app _ s ∧ W.δ 0 e = x := by
  have e := homotopyEdge (cocone x) s
  rw [ι₀_cocone, ι₁_cocone, const_app_vertex] at e
  exact ⟨e.edge, e.src_eq, e.tgt_eq⟩

/-- Every edge that ends at `x` gives a vertex of the fat slice over `x` whose projection is
the origin of the edge. -/
theorem exists_vertex_of_edge (e : W _⦋1⦌) (x : W _⦋0⦌) (hx : W.δ 0 e = x) :
    ∃ s : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌,
      (forget (yonedaEquiv.symm x)).app _ s = W.δ 1 e := by
  subst hx
  have h₁ : (yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = W.δ 0 e := by
    rw [← δ_zero_yonedaEquiv, Equiv.apply_symm_apply]
  have h₀ : (yonedaEquiv.symm e).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = W.δ 1 e := by
    rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply]
  refine ⟨⟨⟨(snd Δ[0] Δ[0] ▷ Δ[1]) ≫ snd Δ[0] Δ[1] ≫ yonedaEquiv.symm e, const (W.δ 1 e)⟩,
    ?_, ?_⟩, yonedaEquiv_const _⟩
  · rw [ι₀_comp_assoc, ← Category.assoc (ι₀ : Δ[0] ⟶ _), ι₀_snd, const_comp, h₀, comp_const,
      comp_const]
  · rw [ι₁_comp_assoc, ← Category.assoc (ι₁ : Δ[0] ⟶ _), ι₁_snd, const_comp, h₁]
    congr 1
    exact (Equiv.eq_symm_apply _).2 (yonedaEquiv_const _)

end altSliceOver

section Preimage

variable {X : SSet.{u}} (p : X ⟶ NFin.{u}) (D : X.Subcomplex)
  (m : (underlying p : SSet.{u}) _⦋0⦌)

/-- An object of the part of `D` over `m` gives an edge of the underlying ∞-category of `p`
that ends at `m` and starts at the object of `D` that it projects to. -/
theorem exists_edge_of_vertex_preimage
    (k : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫ (underlying p).ι) :
      SSet.{u}) _⦋0⦌) :
    ∃ e : X _⦋1⦌, e ∈ (underlying p).obj (op ⦋1⦌) ∧
      X.δ 1 e = (D.fromPreimage _ ≫ D.ι).app _ k ∧ X.δ 0 e = m.1 := by
  obtain ⟨E, hE1, hE0⟩ := altSliceOver.exists_edge_of_vertex m k.1
  exact ⟨E.1, E.2, congrArg Subtype.val hE1, congrArg Subtype.val hE0⟩

/-- An edge of the underlying ∞-category of `p` that ends at `m` and starts in `D` gives an
object of the part of `D` over `m` that projects to its origin. -/
theorem exists_vertex_preimage_of_edge (e : X _⦋1⦌) (he : e ∈ (underlying p).obj (op ⦋1⦌))
    (h0 : X.δ 0 e = m.1) (h1 : X.δ 1 e ∈ D.obj (op ⦋0⦌)) :
    ∃ k : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫ (underlying p).ι) :
      SSet.{u}) _⦋0⦌, (D.fromPreimage _ ≫ D.ι).app _ k = X.δ 1 e := by
  obtain ⟨s, hs⟩ := altSliceOver.exists_vertex_of_edge (W := (underlying p : SSet.{u}))
    ⟨e, he⟩ m (Subtype.ext h0)
  have hs' : (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫ (underlying p).ι).app _ s = X.δ 1 e :=
    congrArg Subtype.val hs
  exact ⟨⟨s, by
    change (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫ (underlying p).ι).app _ s ∈ D.obj _
    rw [hs']
    exact h1⟩, hs'⟩

/-- The diagram of the part of `D` over `m`, followed by `p`, is constant at `⟨1⟩`. -/
theorem fromPreimage_ι_comp :
    (D.fromPreimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫ (underlying p).ι) ≫ D.ι) ≫ p =
      const (NFin.pt 1) := by
  change ((D.preimage _).ι ≫ altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫ (underlying p).ι) ≫ p = _
  rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]

/-- The cocone that a map `F` makes on the part of `D` over an object starts at the diagram
of the part of `D`, followed by `F`. -/
theorem ι₀_cocone_preimage_comp {V : SSet.{u}} (F : X ⟶ V) :
    ι₀ ≫ (((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
      (underlying p).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫ (underlying p).ι ≫ F =
        (D.fromPreimage _ ≫ D.ι) ≫ F := by
  rw [Subcomplex.fromPreimage_ι, Category.assoc, ι₀_comp_assoc,
    ← Category.assoc (ι₀ : _ ⟶ _) (altSliceOver.cocone m), altSliceOver.ι₀_cocone]
  simp only [Category.assoc]

/-- The cocone that a map `F` makes on the part of `D` over an object ends at the constant
map at the value of `F` at the object. -/
theorem ι₁_cocone_preimage_comp {V : SSet.{u}} (F : X ⟶ V) :
    ι₁ ≫ (((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
      (underlying p).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫ (underlying p).ι ≫ F =
        const (F.app _ m.1) := by
  rw [Category.assoc, ι₁_comp_assoc, ← Category.assoc (ι₁ : _ ⟶ _) (altSliceOver.cocone m),
    altSliceOver.ι₁_cocone, const_comp, comp_const]
  rfl

end Preimage

namespace PropFam

/-- The value of the origin of a cocone leg implies the value of the vertex. -/
theorem val_of_cocone {K : SSet.{u}} (h : K ⊗ Δ[1] ⟶ (underlying proj.{u} : SSet.{u}))
    (x : (underlying proj.{u} : SSet.{u}) _⦋0⦌) (hx : ι₁ ≫ h = const x) (k : K _⦋0⦌)
    (hk : val ((ι₀ ≫ h).app _ k)) : val x := by
  have hmono := val_mono (yonedaEquiv (CartesianMonoidalCategory.lift (const k) (𝟙 Δ[1]) ≫ h))
  rw [δ_one_component h k, δ_zero_component h k, hx, const_app_vertex] at hmono
  exact hmono hk

/-- A vertex of the symmetric monoidal ∞-category of truth values is a truth value equivalent
to a proposition `Q` exactly when it is the one-member family `(Q)`. -/
theorem exists_val_iff (x : (nerve PropFam.{u}) _⦋0⦌) (Q : Prop) :
    (∃ hx : x ∈ (underlying proj.{u}).obj (op ⦋0⦌), (val ⟨x, hx⟩ ↔ Q)) ↔
      x = nerveEquiv.symm (of fun _ : Fin 1 => Q) := by
  have hQ : nerveEquiv.symm (of fun _ : Fin 1 => Q) ∈ (underlying proj.{u}).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)
  have hval : val ⟨_, hQ⟩ ↔ Q := ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
  constructor
  · rintro ⟨hx, hiff⟩
    exact congrArg Subtype.val (vertex_ext (c := ⟨x, hx⟩) (c' := ⟨_, hQ⟩) (hiff.trans hval.symm))
  · rintro rfl
    exact ⟨hQ, hval⟩

/-- One-member families of propositions are equal exactly when the propositions are
equivalent. -/
theorem nerveEquiv_symm_of_eq_iff (Q Q' : Prop) :
    (nerveEquiv.symm (of fun _ : Fin 1 => Q) : (nerve PropFam.{u}) _⦋0⦌) =
      nerveEquiv.symm (of fun _ : Fin 1 => Q') ↔ (Q ↔ Q') := by
  constructor
  · intro h
    have h1 := congrArg (fun X : PropFam.{u} => X.any) (nerveEquiv.symm.injective h)
    exact ⟨fun hQ => (h1.mp ⟨0, hQ⟩).elim fun _ h => h,
      fun hQ => (h1.mpr ⟨0, hQ⟩).elim fun _ h => h⟩
  · intro h
    rw [propext h]

end PropFam

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

section Invariant

variable (P : C → Prop) (hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P X → P Y)

/-- The truth value of the image of a vertex under the map of an invariant `P`: some member of
the family of the vertex has the property `P`. -/
theorem val_ofInvariant_app (v : (OperadicNerve U hC) _⦋0⦌)
    (hv : (ofInvariant P hP).app _ v ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌)) :
    PropFam.val ⟨(ofInvariant P hP).app _ v, hv⟩ ↔ ∃ i, P ((family v).2 i) := by
  have h : (ofInvariant P hP).app _ v =
      nerveEquiv.symm (PropFam.of fun i => P ((family v).2 i)) :=
    (congrArg ((ofInvariant P hP).app _) (vertex_family v).symm).trans
      (ofInvariant_app_vertex P hP _)
  unfold PropFam.val
  simp only [h]
  rfl

/-- The truth value of the image of the vertex of an object `M` under the map of an invariant
`P` is `P M`. -/
theorem val_ofInvariant_app_pt (M : C)
    (hv : (ofInvariant P hP).app _ (pt U hC M) ∈
      (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌)) :
    PropFam.val ⟨(ofInvariant P hP).app _ (pt U hC M), hv⟩ ↔ P M :=
  (val_ofInvariant_app P hP _ hv).trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩

/-- The image under the map of an invariant of a vertex over `⟨1⟩` is a truth value. -/
theorem ofInvariant_app_mem_underlying (v : (OperadicNerve U hC) _⦋0⦌)
    (hv : (proj U hC).app _ v = NFin.pt 1) :
    (ofInvariant P hP).app _ v ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌) :=
  (vertex_mem_fibre_iff _ _ _).2 hv

include hP in
/-- An invariant is inherited along the edges of the underlying ∞-category: if a member of the
family at the origin of an edge over the identity of `⟨1⟩` has the property `P`, then so does a
member of the family at its end. -/
theorem exists_family_of_edge (e : (OperadicNerve U hC) _⦋1⦌)
    (he : e ∈ (underlying (proj U hC)).obj (op ⦋1⦌)) :
    (∃ i, P ((family ((OperadicNerve U hC).δ 1 e)).2 i)) →
      ∃ i, P ((family ((OperadicNerve U hC).δ 0 e)).2 i) := by
  have he' : (ofInvariant P hP).app _ e ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋1⦌) := he
  have hmono := PropFam.val_mono ⟨_, he'⟩
  have h1 : ((underlying PropFam.proj.{u + 1} : SSet.{u + 1}).δ 1
      ⟨(ofInvariant P hP).app _ e, he'⟩).1 =
      (ofInvariant P hP).app _ ((OperadicNerve U hC).δ 1 e) :=
    (SSet.δ_naturality_apply (ofInvariant P hP) (1 : Fin 2) e).symm
  have h0 : ((underlying PropFam.proj.{u + 1} : SSet.{u + 1}).δ 0
      ⟨(ofInvariant P hP).app _ e, he'⟩).1 =
      (ofInvariant P hP).app _ ((OperadicNerve U hC).δ 0 e) :=
    (SSet.δ_naturality_apply (ofInvariant P hP) (0 : Fin 2) e).symm
  intro h
  refine (val_ofInvariant_app P hP _ (h0 ▸ Subtype.property _)).1 ?_
  have h' := hmono ((iff_of_eq (congrArg PropFam.val (Subtype.ext h1))).2
    ((val_ofInvariant_app P hP _ (h1 ▸ Subtype.property _)).2 h))
  exact (iff_of_eq (congrArg PropFam.val (Subtype.ext h0))).1 h'

/-- Colimits of the truth values of an invariant `P`: for a diagram `d` of vertices over
`⟨1⟩`, a vertex `x` of the symmetric monoidal ∞-category of truth values is the vertex of a
colimit cocone, in the underlying ∞-category, on the diagram `d` followed by the map of `P`
exactly when `x` is a truth value that holds if and only if some member of a family of the
diagram has the property `P`. -/
theorem exists_isColimitCocone_comp_ofInvariant_iff {K : SSet.{u + 1}}
    (d : K ⟶ OperadicNerve U hC) (hd : d ≫ proj U hC = const (NFin.pt 1))
    (x : (nerve PropFam.{u + 1}) _⦋0⦌) :
    (∃ (h : K ⊗ Δ[1] ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x' : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      ι₀ ≫ h ≫ (underlying PropFam.proj.{u + 1}).ι = d ≫ ofInvariant P hP ∧ x'.1 = x ∧
        IsColimitCocone h x') ↔
      ∃ hx : x ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌),
        (PropFam.val ⟨x, hx⟩ ↔ ∃ (k : K _⦋0⦌) (i : _), P ((family (d.app _ k)).2 i)) := by
  have hR : (d ≫ ofInvariant P hP) ≫ PropFam.proj = const (NFin.pt 1) := by
    rw [Category.assoc, ofInvariant_comp_proj, hd]
  let D : K ⟶ (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) :=
    Subcomplex.lift _ (range_le_fibre _ _ _ hR)
  have hD : D ≫ (underlying PropFam.proj.{u + 1}).ι = d ≫ ofInvariant P hP :=
    Subcomplex.lift_ι _ _
  have hval : ∀ k : K _⦋0⦌, PropFam.val (D.app _ k) ↔ ∃ i, P ((family (d.app _ k)).2 i) :=
    fun k => val_ofInvariant_app P hP (d.app _ k) (D.app _ k).2
  constructor
  · rintro ⟨h, x', he, rfl, hcol⟩
    have h₀ : ι₀ ≫ h = D := by
      rw [← cancel_mono (underlying PropFam.proj.{u + 1}).ι, Category.assoc, he, hD]
    refine ⟨x'.2, ((PropFam.exists_isColimitCocone_iff D x').1 ⟨h, h₀, hcol⟩).trans ?_⟩
    exact exists_congr hval
  · rintro ⟨hx, hiff⟩
    obtain ⟨h, h₀, hcol⟩ := (PropFam.exists_isColimitCocone_iff D ⟨x, hx⟩).2
      (hiff.trans (exists_congr fun k => (hval k).symm))
    exact ⟨h, ⟨x, hx⟩, by rw [← Category.assoc, h₀, hD], rfl, hcol⟩

end Invariant

/-- The edge of a morphism between one-member families that discards nothing lies in the
underlying ∞-category. -/
theorem edge_mem_underlying {N M : C} (F : Fam.singleObj U hC N ⟶ Fam.singleObj U hC M)
    (hF : Fam.Hom.index F = some) : edge F ∈ (underlying (proj U hC)).obj (op ⦋1⦌) := by
  refine (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt 1) _).2 ⟨SimplexCategory.const _ _ 0, ?_⟩
  rw [proj_app_edge, hF]
  exact ComposableArrows.ext₁ rfl rfl rfl

section Over

variable (P : C → Prop) (hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P X → P Y)
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
  (D : (OperadicNerve U hC).Subcomplex) (R : C → Prop)
  (hD : ∀ v : (OperadicNerve U hC) _⦋0⦌, v ∈ D.obj (op ⦋0⦌) ↔ ∀ i, R ((family v).2 i))
  (M : C) (m : (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌) (hm : m.1 = pt U hC M)

include hinj hD hm in
/-- Let `D` be the simplicial subset of the families all of whose members have the property
`R`.  A morphism to `M` from an object `N` with the property `R` gives an object of the part of
`D` over `M` that projects to `N`. -/
theorem exists_vertex_preimage_of_hom {N : C} (hN : R N) (g : N ⟶ M) :
    ∃ k : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj U hC)).ι) : SSet.{u + 1}) _⦋0⦌,
      (D.fromPreimage _ ≫ D.ι).app _ k = pt U hC N := by
  let F : Fam.singleObj U hC N ⟶ Fam.singleObj U hC M :=
    Fam.Hom.ofCopies (m := 1) (n := 1) id (fun _ => g) (fun _ => hinj g)
      (fun i i' h _ => absurd (Subsingleton.elim i i') h)
  have he : edge F ∈ (underlying (proj U hC)).obj (op ⦋1⦌) :=
    edge_mem_underlying F (funext fun i => Fam.Hom.index_ofCopies _ _ _ _ i)
  obtain ⟨k, hk⟩ := exists_vertex_preimage_of_edge (proj U hC) D m (edge F) he
    ((δ_zero_edge F).trans hm.symm)
    (by rw [δ_one_edge]; exact (hD _).2 fun _ => hN)
  exact ⟨k, hk.trans (δ_one_edge F)⟩

include hinj hD hm in
/-- Let `D` be the simplicial subset of the families all of whose members have the property
`R`.  Some object of the part of `D` over an object `M` has a member with the property `P`
exactly when some object of `C` with the properties `R` and `P` has a morphism to `M`. -/
theorem exists_vertex_preimage_iff :
    (∃ (k : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj U hC)).ι) : SSet.{u + 1}) _⦋0⦌) (i : _),
        P ((family ((D.fromPreimage _ ≫ D.ι).app _ k)).2 i)) ↔
      ∃ N : C, R N ∧ Nonempty (N ⟶ M) ∧ P N := by
  constructor
  · rintro ⟨k, i, hi⟩
    obtain ⟨e, he, h1, h0⟩ := exists_edge_of_vertex_preimage (proj U hC) D m k
    have hk : (D.fromPreimage _ ≫ D.ι).app _ k ∈ D.obj (op ⦋0⦌) := k.2
    have hQ : ∀ ⦃X Y : C⦄, (X ⟶ Y) → (∃ N, R N ∧ Nonempty (N ⟶ X) ∧ P N) →
        ∃ N, R N ∧ Nonempty (N ⟶ Y) ∧ P N :=
      fun X Y f ⟨N, hN, ⟨g⟩, hPN⟩ => ⟨N, hN, ⟨g ≫ f⟩, hPN⟩
    have := exists_family_of_edge (fun X => ∃ N, R N ∧ Nonempty (N ⟶ X) ∧ P N) hQ e he
      (by rw [h1]; exact ⟨i, _, (hD _).1 hk i, ⟨𝟙 _⟩, hi⟩)
    rw [h0, hm] at this
    obtain ⟨j, hj⟩ := this
    exact hj
  · rintro ⟨N, hN, ⟨g⟩, hPN⟩
    obtain ⟨k, hk⟩ := exists_vertex_preimage_of_hom hinj D R hD M m hm hN g
    refine ⟨k, ?_⟩
    rw [hk]
    exact ⟨(0 : Fin 1), hPN⟩

include hinj hD hm in
/-- Colimits over the part of `D` over an object, with values in truth values.  Let `D` be the
simplicial subset of the families all of whose members have the property `R`, and let `P` be
an invariant.  A vertex is a colimit of the diagram, on the part of `D` over `M`, of the
restriction to `D` of the map of `P` exactly when it is the truth value of: some object with
the properties `R` and `P` has a morphism to `M`. -/
theorem exists_isColimitCocone_preimage_ofInvariant_iff (x : (nerve PropFam.{u + 1}) _⦋0⦌) :
    (∃ (h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj U hC)).ι) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x' : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      ι₀ ≫ h ≫ (underlying PropFam.proj.{u + 1}).ι =
        D.fromPreimage _ ≫ D.ι ≫ ofInvariant P hP ∧ x'.1 = x ∧ IsColimitCocone h x') ↔
      x = nerveEquiv.symm
        (PropFam.of fun _ : Fin 1 => ∃ N : C, R N ∧ Nonempty (N ⟶ M) ∧ P N) := by
  have key := exists_isColimitCocone_comp_ofInvariant_iff P hP (D.fromPreimage _ ≫ D.ι)
    (fromPreimage_ι_comp (proj U hC) D m) x
  rw [Category.assoc] at key
  rw [key, ← PropFam.exists_val_iff]
  exact exists_congr fun hx =>
    iff_congr Iff.rfl (exists_vertex_preimage_iff P hinj D R hD M m hm)

/-- The cocone that the map of an invariant makes on the part of a simplicial subset over an
object is a cocone in the underlying ∞-category of truth values, with the value of the map at
the object as its vertex. -/
theorem exists_cocone_cocone_ofInvariant :
    ∃ (h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj U hC)).ι) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{u + 1}).ι =
        (((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (proj U hC)).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            (underlying (proj U hC)).ι ≫ ofInvariant P hP ∧
        x.1 = (ofInvariant P hP).app _ m.1 ∧ ι₁ ≫ h = const x := by
  have hmem : (ofInvariant P hP).app _ m.1 ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌) :=
    ofInvariant_app_mem_underlying P hP _ ((vertex_mem_fibre_iff _ _ _).1 m.2)
  have hR : ((((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
      (underlying (proj U hC)).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
        (underlying (proj U hC)).ι ≫ ofInvariant P hP) ≫ PropFam.proj =
      const (NFin.pt 1) := by
    simp only [Category.assoc]
    rw [ofInvariant_comp_proj, fibre_ι_comp, comp_const, comp_const]
  let h := Subcomplex.lift _ (range_le_fibre _ _ _ hR)
  have he : h ≫ (underlying PropFam.proj.{u + 1}).ι = _ := Subcomplex.lift_ι _ _
  refine ⟨h, ⟨_, hmem⟩, he, rfl, ?_⟩
  rw [← cancel_mono (underlying PropFam.proj.{u + 1}).ι, Category.assoc, he,
    ι₁_cocone_preimage_comp]
  rfl

include hinj hD hm in
/-- Left Kan extensions from `D` at an object, with values in truth values.  Let `D` be the
simplicial subset of the families all of whose members have the property `R`, and let `P` be
an invariant.  The cocone that the map of `P` makes on the part of `D` over `M` is a colimit
cocone exactly when `M` has the property `P` only if some object with the properties `R` and
`P` has a morphism to `M`. -/
theorem exists_isColimitCocone_cocone_ofInvariant_iff :
    (∃ (h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj U hC)).ι) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{u + 1} : SSet.{u + 1}))
      (x : (underlying PropFam.proj.{u + 1} : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying PropFam.proj.{u + 1}).ι =
        (((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
          (underlying (proj U hC)).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
            (underlying (proj U hC)).ι ≫ ofInvariant P hP ∧
        x.1 = (ofInvariant P hP).app _ m.1 ∧ IsColimitCocone h x) ↔
      (P M → ∃ N : C, R N ∧ Nonempty (N ⟶ M) ∧ P N) := by
  have hmem : (ofInvariant P hP).app _ m.1 ∈ (underlying PropFam.proj.{u + 1}).obj (op ⦋0⦌) :=
    ofInvariant_app_mem_underlying P hP _ ((vertex_mem_fibre_iff _ _ _).1 m.2)
  have hfam : (∃ i, P ((family m.1).2 i)) ↔ P M := by
    rw [hm]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(0 : Fin 1), h⟩⟩
  have hvalm : PropFam.val ⟨_, hmem⟩ ↔ P M := (val_ofInvariant_app P hP m.1 hmem).trans hfam
  have hval : ∀ h : (D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
        (underlying (proj U hC)).ι) : SSet.{u + 1}) ⊗ Δ[1] ⟶
          (underlying PropFam.proj.{u + 1} : SSet.{u + 1}),
      h ≫ (underlying PropFam.proj.{u + 1}).ι =
        (((D.preimage (altSliceOver.forget (SSet.yonedaEquiv.symm m) ≫
            (underlying (proj U hC)).ι)).ι ▷ Δ[1]) ≫ altSliceOver.cocone m) ≫
              (underlying (proj U hC)).ι ≫ ofInvariant P hP →
      ∀ k, PropFam.val ((ι₀ ≫ h).app _ k) ↔
        ∃ i, P ((family ((D.fromPreimage _ ≫ D.ι).app _ k)).2 i) := by
    intro h he k
    have h1 : ((ι₀ ≫ h).app _ k).1 =
        (ofInvariant P hP).app _ ((D.fromPreimage _ ≫ D.ι).app _ k) := by
      have := congrArg (fun φ => (ι₀ ≫ φ).app (op ⦋0⦌) k) he
      rw [ι₀_cocone_preimage_comp] at this
      exact this
    exact (iff_of_eq (congrArg PropFam.val (Subtype.ext h1))).trans
      (val_ofInvariant_app P hP _ (h1 ▸ Subtype.property _))
  constructor
  · rintro ⟨h, x, he, hx, hcol⟩ hPM
    obtain ⟨-, hsup⟩ := (PropFam.isColimitCocone_iff h x).1 hcol
    obtain rfl : x = ⟨_, hmem⟩ := Subtype.ext hx
    obtain ⟨k, hk⟩ := hsup (hvalm.2 hPM)
    exact (exists_vertex_preimage_iff P hinj D R hD M m hm).1 ⟨k, (hval h he k).1 hk⟩
  · intro himp
    obtain ⟨h, x, he, hx, hcone⟩ := exists_cocone_cocone_ofInvariant P hP D m
    obtain rfl : x = ⟨_, hmem⟩ := Subtype.ext hx
    refine ⟨h, _, he, rfl, (PropFam.isColimitCocone_iff h _).2 ⟨hcone, fun hv => ?_⟩⟩
    obtain ⟨k, hk⟩ := (exists_vertex_preimage_iff P hinj D R hD M m hm).2 (himp (hvalm.1 hv))
    exact ⟨k, (hval h he k).2 hk⟩

end Over

end OperadicNerve

end InfinityCat
