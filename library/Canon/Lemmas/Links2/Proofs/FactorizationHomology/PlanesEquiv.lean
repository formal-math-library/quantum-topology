/-
Coherent data on families of planes are disk algebras on families of planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reading.UnarySimplices
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.PlanesMap

/-!
# Coherent data on families of planes and disk algebras

The proofs describe a disk algebra with the presentable linear category `A` as value at the plane by
coherent data on the families of planes (`FactorizationHomology.Bridge.PlanesPseudo`).

## Main results

* `planesEquiv`: coherent data that are strict at identities are the same as the maps from the
  families of planes to the presentable linear categories, over the pointed finite sets, that send
  `n` planes to `n` copies of `A`.
* `existsUnique_presents`: an official disk algebra that sends `n` planes to `n` copies of `A` is on
  the families of planes given by exactly one such collection of coherent data.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology
  FactorizationHomology.Bridge PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace Published2.Links.FactorizationHomology

section

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- Every 2-simplex of an operadic nerve is the triangle of two morphisms of families and a path to
their composite. -/
theorem exists_eq_triangle (σ : (OperadicNerve U hC) _⦋2⦌) :
    ∃ (X Y Z : OperadicNerve.Fam U hC) (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z) (γ : Path h (f ≫ g)),
      σ = OperadicNerve.triangle f g γ := by
  let S : EnrichedFunctor SSet.{w + 1} (SimplicialThickening (ULift.{w + 1} (Fin 3)))
    (OperadicNerve.Fam U hC) := σ
  have h₀₁ : (⟨0⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨1⟩ := by decide
  have h₁₂ : (⟨1⟩ : ULift.{w + 1} (Fin 3)) ≤ ⟨2⟩ := by decide
  let v : CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 3)) ⟨2⟩ (h₀₁.trans h₁₂) ⟶
      CoherentNerve.edgePath (⟨0⟩ : ULift.{w + 1} (Fin 3)) ⟨1⟩ h₀₁ ≫
        CoherentNerve.edgePath (⟨1⟩ : ULift.{w + 1} (Fin 3)) ⟨2⟩ h₁₂ :=
    OrderData.pathHom (OrderData.edgePath_subset_comp h₀₁ h₁₂)
  refine ⟨_, _, _, pointHom S (CoherentNerve.edgePath _ _ h₀₁),
    pointHom S (CoherentNerve.edgePath _ _ h₁₂), _,
    (segmentPath S v).cast rfl (pointHom_comp S _ _).symm, ?_⟩
  refine (CoherentNerve.eq_triangle S).trans ?_
  exact CoherentNerve.triangle_congr rfl rfl ((pathEdge_segmentPath S v).trans
    (congrArg (pathSimplex S) (OrderData.subsingleton_pathHom v _))).symm _ _

end

/-- Every 2-simplex of families of planes is the triangle of two morphisms of families of planes and
a path to their composite. -/
theorem exists_eq_partTriangle (σ : (familyPart IsPlanes.{w} : SSet.{w + 2}) _⦋2⦌) :
    ∃ (l m n : ℕ) (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
      (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
      (h : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n) (γ : Path h (f ≫ g)),
      σ = (partTriangle (P := fullPart IsPlanes.{w}) (X := planesObj l)
        (Y := planesObj m) (Z := planesObj n) f g γ).simplex := by
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨X, Y, Z, f, g, h, γ, rfl⟩ := exists_eq_triangle σ
  have hX : IsPlanes X := hσ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
  have hY : IsPlanes Y := hσ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)
  have hZ : IsPlanes Z := hσ (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
  obtain ⟨l, P⟩ := X
  obtain ⟨m, Q⟩ := Y
  obtain ⟨n, R⟩ := Z
  obtain rfl : P = fun _ => Surface.plane false := funext (eq_plane_of_isPlanes hX)
  obtain rfl : Q = fun _ => Surface.plane false := funext (eq_plane_of_isPlanes hY)
  obtain rfl : R = fun _ => Surface.plane false := funext (eq_plane_of_isPlanes hZ)
  exact ⟨l, m, n, f, g, h, γ, Subtype.ext (OperadicNerve.triangle_congr rfl rfl fun _ => rfl)⟩

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w + 1} k}

/-- Coherent data have at most one map with their values. -/
theorem Presents.map_unique {V : PlanesPseudo A}
    {F F' : (familyPart IsPlanes.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k} (h : Presents V F)
    (h' : Presents V F') : F = F' :=
  eq_of_app_two fun σ => by
    obtain ⟨l, m, n, f, g, c, γ, rfl⟩ := exists_eq_partTriangle σ
    exact (h l m n f g c γ).trans (h' l m n f g c γ).symm

/-- A triangle of presentable categories determines its data. -/
theorem triangle_eq_imp {X Y Z : PrOp.Fam.{w} k} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {h h' : X ⟶ Z}
    {a : h ⟶ f ≫ g} {a' : h' ⟶ f' ≫ g'} (e : PrOp.triangle f g a = PrOp.triangle f' g' a') :
    f = f' ∧ g = g' ∧ h = h' ∧ HEq a a' := by
  obtain rfl : f = f' := PrOp.edge_injective ((PrOp.δ_two_triangle f g a).symm.trans
    ((congrArg _ e).trans (PrOp.δ_two_triangle f' g' a')))
  obtain rfl : g = g' := PrOp.edge_injective ((PrOp.δ_zero_triangle f g a).symm.trans
    ((congrArg _ e).trans (PrOp.δ_zero_triangle f g' a')))
  obtain rfl : h = h' := PrOp.edge_injective ((PrOp.δ_one_triangle f g a).symm.trans
    ((congrArg _ e).trans (PrOp.δ_one_triangle f g a')))
  exact ⟨rfl, rfl, rfl, heq_of_eq (PrOp.triangle_injective f g e)⟩

/-- Coherent data with the same values are equal. -/
theorem planesPseudo_ext {V V' : PlanesPseudo A} (hval : V.val = V'.val)
    (hcomp : ∀ {l m n : ℕ} (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
      (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
      (h : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n) (e : f ≫ g = h),
      HEq (V.comp f g h e) (V'.comp f g h e))
    (hunit : ∀ n, HEq (V.unit n) (V'.unit n)) : V = V' := by
  obtain ⟨val, _, comp, unit, _, _, _, _, _⟩ := V
  obtain ⟨val', _, comp', unit', _, _, _, _, _⟩ := V'
  obtain rfl : val = val' := hval
  obtain rfl : @comp = @comp' := by
    funext l m n f g h e
    exact eq_of_heq (hcomp f g h e)
  obtain rfl : unit = unit' := funext fun n => eq_of_heq (hunit n)
  rfl

theorem Presents.apply {V : PlanesPseudo A}
    {F : (familyPart IsPlanes.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k} (hF : Presents V F) {l m n : ℕ}
    (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    {h c : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n} (e : f ≫ g = c) (γ : Path h c) :
    F.app (op ⦋2⦌) (partTriangle (P := fullPart IsPlanes.{w}) (X := planesObj l)
      (Y := planesObj m) (Z := planesObj n) f g (γ.cast rfl e)).simplex =
      PrOp.triangle ((V.val l m).obj ⟨f⟩) ((V.val m n).obj ⟨g⟩)
        ((V.val l n).map (X := ⟨h⟩) (Y := ⟨c⟩) (Path.Homotopic.Quotient.mk γ) ≫
          V.comp f g c e) := by
  subst e
  exact hF l m n f g h γ

theorem obj_eq_comp_unit {V : PlanesPseudo A} (hV : ∀ n, ∃ h, V.unit n = eqToHom h) {m n : ℕ}
    (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n) :
    (V.val m n).obj ⟨f⟩ = (V.val m n).obj ⟨f⟩ ≫ (V.val n n).obj ⟨𝟙 _⟩ := by
  rw [(hV n).choose, Category.comp_id]

theorem eqToHom_heq_eqToHom {C : Type*} [Category* C] {a b c : C} (h : a = c) (h' : b = c) :
    HEq (eqToHom h) (eqToHom h') := by
  subst h h'
  rfl

/-- Coherent data that are strict at identities are determined by their map. -/
theorem Presents.data_unique {V V' : PlanesPseudo A} (hV : ∀ n, ∃ h, V.unit n = eqToHom h)
    (hV' : ∀ n, ∃ h, V'.unit n = eqToHom h)
    {F : (familyPart IsPlanes.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k} (h : Presents V F)
    (h' : Presents V' F) : V = V' := by
  have hval : V.val = V'.val := by
    funext m n
    refine Functor.hext (fun f => ?_) fun f g q => ?_
    · exact (triangle_eq_imp ((h.apply f.as (𝟙 _) (Category.comp_id _) (Path.refl _)).symm.trans
        (h'.apply f.as (𝟙 _) (Category.comp_id _) (Path.refl _)))).1
    · induction q using Quotient.ind with | _ γ =>
      have e := (triangle_eq_imp ((h.apply g.as (𝟙 _) (Category.comp_id _) γ).symm.trans
        (h'.apply g.as (𝟙 _) (Category.comp_id _) γ))).2.2.2
      rw [comp_id_right_eq V hV g.as (obj_eq_comp_unit hV g.as),
        comp_id_right_eq V' hV' g.as (obj_eq_comp_unit hV' g.as)] at e
      exact (comp_eqToHom_heq _ _).symm.trans (e.trans (comp_eqToHom_heq _ _))
  refine planesPseudo_ext hval (fun {l m n} f g c e => ?_) fun n => ?_
  · have e := (triangle_eq_imp ((h.apply f g e (Path.refl _)).symm.trans
      (h'.apply f g e (Path.refl _)))).2.2.2
    have hid (V : PlanesPseudo A) (x) : (V.val l n).map
        (X := ⟨c⟩) (Y := ⟨c⟩) (Path.Homotopic.Quotient.mk (Path.refl c)) ≫ V.comp f g c x =
          V.comp f g c x :=
      (congrArg (· ≫ _) ((V.val l n).map_id ⟨c⟩)).trans (Category.id_comp _)
    exact (heq_of_eq (hid V _)).symm.trans (e.trans (heq_of_eq (hid V' _)))
  · obtain ⟨u, hu⟩ := hV n
    obtain ⟨u', hu'⟩ := hV' n
    rw [hu, hu']
    exact eqToHom_heq_eqToHom u u'

/-- The value at a family of planes of a map that has the values of coherent data. -/
theorem Presents.app_vertex {V : PlanesPseudo A}
    {F : (familyPart IsPlanes.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k} (h : Presents V F) (n : ℕ) :
    F.app (op ⦋0⦌) (partVertex (planesObj n)) = PrOp.vertex (planesPower A n) := by
  have t := partTriangle (P := fullPart IsPlanes.{w}) (X := planesObj n) (Y := planesObj n)
    (Z := planesObj n) (𝟙 _) (𝟙 _) (Path.refl _)
  have e := congrArg ((PrOp.{w} k).δ 2) (h n n n (𝟙 _) (𝟙 _) _ (Path.refl _))
  rw [PrOp.δ_two_triangle, ← SSet.δ_naturality_apply, SSet.Edge.CompStruct.d₂] at e
  have e' := congrArg ((PrOp.{w} k).δ 1) e
  rw [PrOp.δ_one_edge, ← SSet.δ_naturality_apply, SSet.Edge.src_eq] at e'
  exact e'

/-- The maps over the pointed finite sets from the families of planes to the presentable categories
that send the family of `n` planes to the family of `n` copies of `A`. -/
abbrev PlanesHom (A : Pr.{w, w, w + 1} k) : Type (w + 2) :=
  {F : (familyPart IsPlanes.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k //
    F ≫ PrOp.proj k = (familyPart IsPlanes.{w}).ι ≫ OperadicNerve.proj _ _ ∧
      ∀ n, F.app (op ⦋0⦌) (partVertex (planesObj n)) = PrOp.vertex (planesPower A n)}

theorem obj_ofHom {F : (familyPart IsPlanes.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (hF : ∀ n, F.app (op ⦋0⦌) (partVertex (planesObj n)) = PrOp.vertex (planesPower A n)) :
    (CellMap.ofHom F).obj = fun v => planesPower A (OperadicNerve.family v.1).1 := by
  funext v
  have hv : v = partVertex (planesObj (OperadicNerve.family v.1).1) :=
    Subtype.ext ((OperadicNerve.vertex_family v.1).symm.trans
      (congrArg OperadicNerve.vertex ((vertex_mem_fullSubcomplex_iff _).1 v.2)))
  rw [CellMap.obj_eq_family, CellMap.toHom_ofHom]
  refine (congrArg (fun v => PrOp.family (F.app _ v)) hv).trans ?_
  exact (congrArg PrOp.family (hF _)).trans (PrOp.family_vertex _)

/-- The coherent data of a map. -/
def ofPlanesHom (F : PlanesHom A) : PlanesPseudo A :=
  ofData (CellMap.ofHom F.1) (obj_ofHom F.2.2)
    ((congrArg (· ≫ PrOp.proj k) (CellMap.toHom_ofHom F.1)).trans F.2.1)

theorem presents_ofPlanesHom (F : PlanesHom A) : Presents (ofPlanesHom F) F.1 :=
  cast (congrArg (Presents (ofPlanesHom F)) (CellMap.toHom_ofHom F.1)) (presents_ofData _ _ _)

theorem unit_ofPlanesHom (F : PlanesHom A) (n : ℕ) : ∃ h, (ofPlanesHom F).unit n = eqToHom h :=
  ⟨readHom_id (powersData _ _) (X := planesObj n), rfl⟩

/-- **Coherent data on planes are maps on families of planes.**  Coherent data on the embeddings of
planes and their isotopies, with value `A` at the plane and strict at identities, are the same as
the maps of simplicial sets, over the pointed finite sets, from the families of planes to the
presentable `k`-linear categories that send `n` planes to `n` copies of `A`.  The map of `V` has the
values of `V` (`presents_planesMap`). -/
def planesEquiv (A : Pr.{w, w, w + 1} k) :
    {V : PlanesPseudo A // ∀ n, ∃ h, V.unit n = eqToHom h} ≃ PlanesHom A where
  toFun V := ⟨planesMap V.1 V.2, (toFamPseudo V.1 V.2).toMap_proj _ _,
    (presents_planesMap V.1 V.2).app_vertex⟩
  invFun F := ⟨ofPlanesHom F, unit_ofPlanesHom F⟩
  left_inv V := Subtype.ext (Presents.data_unique (unit_ofPlanesHom _) V.2 (presents_ofPlanesHom _)
    (presents_planesMap V.1 V.2))
  right_inv F := Subtype.ext (Presents.map_unique (presents_planesMap _ (unit_ofPlanesHom F))
    (presents_ofPlanesHom F))

/-- Families of planes are families of disjoint unions of planes. -/
theorem familyPart_isPlanes_le :
    familyPart IsPlanes.{w} ≤ Disk2Op.{w + 1} false false := fun _ σ hσ v l => by
  have e := eq_plane_of_isPlanes (hσ v) l
  exact e ▸ Disk2Op.isDiskUnion_plane

/-- **Disk algebras are coherent data on planes.**  Let `𝔸` be, officially, an algebra over disjoint
unions of oriented planes in the presentable `k`-linear categories that sends `n` planes to `n`
copies of `A`.  Then on the families of planes it is given by coherent data with value `A`: there
are exactly one such data that are strict at identities and whose functors, isomorphisms for
isotopies and comparisons for composites are the values of `𝔸`. -/
theorem existsUnique_presents
    {𝔸 : (Disk2Op.{w + 1} false false : SSet.{w + 2}) ⟶ PrOp.{w} k}
    (h𝔸 : IsDiskAlgebra false false (PrOp.proj.{w} k) 𝔸)
    (hA : ∀ n, (SSet.Subcomplex.homOfLE familyPart_isPlanes_le ≫ 𝔸).app (op ⦋0⦌)
      (partVertex (planesObj n)) = PrOp.vertex (planesPower A n)) :
    ∃! V : PlanesPseudo A, (∀ n, ∃ h, V.unit n = eqToHom h) ∧
      Presents V (SSet.Subcomplex.homOfLE familyPart_isPlanes_le ≫ 𝔸) := by
  let F : PlanesHom A := ⟨SSet.Subcomplex.homOfLE familyPart_isPlanes_le ≫ 𝔸,
    congrArg (SSet.Subcomplex.homOfLE familyPart_isPlanes_le ≫ ·) h𝔸.2.1, hA⟩
  exact ⟨ofPlanesHom F, ⟨unit_ofPlanesHom F, presents_ofPlanesHom F⟩, fun V hV =>
    Presents.data_unique hV.1 (unit_ofPlanesHom F) hV.2 (presents_ofPlanesHom F)⟩

end Published2.Links.FactorizationHomology

end
