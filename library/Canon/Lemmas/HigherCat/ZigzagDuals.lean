import Canon.HigherCat.ComponentCategory
import Canon.Lemmas.CobordismLow.DimensionOne.FullyDualizable
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.EdgeImage
import Canon.Lemmas.HigherCat.EdgeNaturality
import Canon.Lemmas.HigherCat.GammaZigzag
import Canon.Lemmas.HigherCat.InvertibleGammaLine

/-!
# Symmetric monoidal Segal spaces with zigzags have duals

A curve in the shape of an S is a zigzag: it consists of a cup beside a strand and, after them, a
strand beside a cap, and it can be straightened. This file says what that means for a `Γ`-object in
simplicial spaces which need not be a Segal space, such as the framed bordisms, and proves that a
symmetric monoidal Segal space has duals as soon as it receives enough zigzags from it.

## Main definitions and results

* `AdditionalLemmas.IsZigzag`: two edges over `⟨2⟩` that form a zigzag.
* `AdditionalLemmas.hasDuals_of_isZigzag`: zigzags on both sides of every object give duals.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

namespace AdditionalLemmas

open HigherCat HigherCat.SegalDiagram CobordismLow CobordismLow.DualLink NUpleSimplicialSpace

section EqToHom

variable {C D : Type*} [Category* C] [Category* D]

theorem eqToIso_app_inv {F G : C ⥤ D} (h : F = G) (X : C) :
    ((eqToIso h).app X).inv = eqToHom (Functor.congr_obj h X).symm := by
  subst h
  rfl

theorem eqToIso_app_hom {F G : C ⥤ D} (h : F = G) (X : C) :
    ((eqToIso h).app X).hom = eqToHom (Functor.congr_obj h X) := by
  subst h
  rfl

theorem comp_eqToHom_comp_eqToHom {X Y Z : C} (f : X ⟶ Y) (h : Y = Z) (h' : Z = Y) :
    (f ≫ eqToHom h) ≫ eqToHom h' = f := by
  simp

theorem eqToHom_comp_eqToHom_comp {X Y Z : C} (f : X ⟶ Y) (h : X = Z) (h' : Z = X) :
    eqToHom h ≫ eqToHom h' ≫ f = f := by
  simp

end EqToHom

section Strand

variable {X Y : SimplicialObject SSet.{0}} {e : (X _⦋1⦌) _⦋0⦌}

/-- An edge of a simplicial space is a strand if paths join it to a degenerate edge. -/
def IsStrand (X : SimplicialObject SSet.{0}) (e : (X _⦋1⦌) _⦋0⦌) : Prop :=
  ∃ v : (X _⦋0⦌) _⦋0⦌, SSet.π₀.mk e = SSet.π₀.mk ((X.σ 0).app (op ⦋0⦌) v)

theorem IsStrand.map (φ : X ⟶ Y) (h : IsStrand X e) :
    IsStrand Y ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) := by
  obtain ⟨v, hv⟩ := h
  refine ⟨(φ.app (op ⦋0⦌)).app (op ⦋0⦌) v, (congrArg (SSet.mapπ₀ (φ.app (op ⦋1⦌))) hv).trans ?_⟩
  exact congrArg SSet.π₀.mk
    (congrArg (fun ψ => ψ.app (op ⦋0⦌) v) (φ.naturality (SimplexCategory.σ 0).op))

/-- In a Segal space strands are invertible. -/
theorem IsStrand.isInvertible (hX : IsSegalSpace X) (h : IsStrand X e) : IsInvertible X e := by
  obtain ⟨v, hv⟩ := h
  exact (isInvertible_congr_of_π₀_mk_eq hX.1 hv).2 (isInvertible_degenerate X v)

end Strand

/-- The image of a point of the level `k` under a map of simplicial spaces. -/
noncomputable abbrev push {X Y : NUpleSimplicialSpace.{0} (0 + 1)} (f : X ⟶ Y) {k : ℕ}
    (a : (X.zeroSlice _⦋k⦌) _⦋0⦌) : (Y.zeroSlice _⦋k⦌) _⦋0⦌ :=
  ((zeroSliceHom f).app (op ⦋k⦌)).app (op ⦋0⦌) a

variable {P Q : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} {m : ℕ}

/-- Maps of `Γ`-objects commute with the maps of `Γ`. -/
theorem push_naturality (F : Q ⟶ P) {a b : SegalGamma} (d : a ⟶ b) {k : ℕ}
    (z : ((Q.obj a).zeroSlice _⦋k⦌) _⦋0⦌) :
    push (F.app b) (push (Q.map d) z) = push (P.map d) (push (F.app a) z) :=
  congrArg (fun ψ => (ψ.app (op ((consFunctor 0).obj (⦋k⦌, zeroIndex 0)))).app (op ⦋0⦌) z)
    (F.naturality d)

/-- Edges `f` and `g` over `⟨2⟩` form a zigzag at an object `w` over `⟨m⟩`: `f` ends at the image
of `w` under `u` and `g` starts at its image under `v`, the part `i` of `f` and the other part of
`g` are strands, the remaining parts, the cup and the cap, start and end at the unit, and the folds
of `f` and `g` are the short sides of a triangle whose long side is a strand. -/
structure IsZigzag (P : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)) {m : ℕ}
    (w : ((P.obj m).zeroSlice _⦋0⦌) _⦋0⦌) (u v : @Quiver.Hom SegalGamma _ m (2 : ℕ)) (i : Fin 2)
    (f g : ((P.obj (2 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌) : Prop where
  target_eq : edgeTarget _ f = push (P.map u) w
  source_eq : edgeSource _ g = push (P.map v) w
  isStrand_fst : IsStrand _ (push (P.map (SegalGamma.segalMorphism 2 i)) f)
  isStrand_snd : IsStrand _ (push (P.map (SegalGamma.segalMorphism 2 i.rev)) g)
  exists_triangle : ∃ t : ((P.obj (1 : ℕ)).zeroSlice _⦋2⦌) _⦋0⦌,
    ((P.obj (1 : ℕ)).zeroSlice.δ 2).app (op ⦋0⦌) t = push (P.map gammaFold) f ∧
      ((P.obj (1 : ℕ)).zeroSlice.δ 0).app (op ⦋0⦌) t = push (P.map gammaFold) g ∧
        IsStrand _ (((P.obj (1 : ℕ)).zeroSlice.δ 1).app (op ⦋0⦌) t)
  exists_source : ∃ e : ((P.obj (0 : ℕ)).zeroSlice _⦋0⦌) _⦋0⦌,
    edgeSource _ (push (P.map (SegalGamma.segalMorphism 2 i.rev)) f) =
      push (P.map gammaFromZero) e
  exists_target : ∃ e : ((P.obj (0 : ℕ)).zeroSlice _⦋0⦌) _⦋0⦌,
    edgeTarget _ (push (P.map (SegalGamma.segalMorphism 2 i)) g) = push (P.map gammaFromZero) e

/-- Maps of `Γ`-objects send zigzags to zigzags. -/
theorem IsZigzag.map (F : Q ⟶ P) {w : ((Q.obj m).zeroSlice _⦋0⦌) _⦋0⦌}
    {u v : @Quiver.Hom SegalGamma _ m (2 : ℕ)} {i : Fin 2}
    {f g : ((Q.obj (2 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌} (h : IsZigzag Q w u v i f g) :
    IsZigzag P (push (F.app m) w) u v i (push (F.app (2 : ℕ)) f) (push (F.app (2 : ℕ)) g) := by
  have hd : ∀ (i : Fin 3) (t : ((Q.obj (1 : ℕ)).zeroSlice _⦋2⦌) _⦋0⦌),
      push (F.app (1 : ℕ)) (((Q.obj (1 : ℕ)).zeroSlice.δ i).app (op ⦋0⦌) t) =
        ((P.obj (1 : ℕ)).zeroSlice.δ i).app (op ⦋0⦌) (push (F.app (1 : ℕ)) t) := fun i t =>
    congrArg (fun ψ => ψ.app (op ⦋0⦌) t)
      ((zeroSliceHom (F.app (1 : ℕ))).naturality (SimplexCategory.δ i).op)
  obtain ⟨t, h₂, h₀, h₁⟩ := h.exists_triangle
  obtain ⟨e, he⟩ := h.exists_source
  obtain ⟨e', he'⟩ := h.exists_target
  refine ⟨?_, ?_, ?_, ?_, ⟨push (F.app (1 : ℕ)) t, ?_, ?_, ?_⟩, ⟨push (F.app (0 : ℕ)) e, ?_⟩,
    ⟨push (F.app (0 : ℕ)) e', ?_⟩⟩
  · rw [edgeTarget_map, h.target_eq, ← push_naturality]
  · rw [edgeSource_map, h.source_eq, ← push_naturality]
  · rw [← push_naturality]
    exact h.isStrand_fst.map _
  · rw [← push_naturality]
    exact h.isStrand_snd.map _
  · rw [← push_naturality, ← h₂]
    exact (hd 2 t).symm
  · rw [← push_naturality, ← h₀]
    exact (hd 0 t).symm
  · exact hd 1 t ▸ h₁.map (zeroSliceHom (F.app (1 : ℕ)))
  · rw [← push_naturality, edgeSource_map, he, ← push_naturality]
  · rw [← push_naturality, edgeTarget_map, he', ← push_naturality]

section Class

variable {w : (P.obj m).Obj} {g : @Quiver.Hom SegalGamma _ m (2 : ℕ)} {x : (P.obj (2 : ℕ)).Obj}

/-- The parts of the class of an edge are the classes of its parts: edges into an image. -/
theorem exists_partInto_homOfEdge (a : ((P.obj (2 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource _ a = (P.obj (2 : ℕ)).objZero x)
    (ht : edgeTarget _ a = (P.obj (2 : ℕ)).objZero (objMap (P.map g) w))
    (d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) {p : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (h : g ≫ d = p) : ∃ hs' ht', partInto (P := hoDiagram P) (W := hoCat.mk w)
      (A := hoCat.mk x) (hoCat.homOfEdge a hs ht) d h =
        hoCat.homOfEdge (x := objMap (P.map d) x) (y := objMap (P.map p) w)
          (push (P.map d) a) hs' ht' := by
  obtain ⟨hs', ht', e⟩ := hoCat.exists_map_homOfEdge_eq (P.map d) a hs ht
  have hy : objMap (P.map d) (objMap (P.map g) w) = objMap (P.map p) w := by
    rw [← h, P.map_comp]
    rfl
  refine ⟨hs', hy ▸ ht', ?_⟩
  have e' := hoCat.homOfEdge_eq_eqToHom_comp _ rfl hy _ hs' ht' hs' (hy ▸ ht')
  rw [eqToHom_refl, Category.id_comp] at e'
  have hc := eqToIso_app_inv (SegalDiagram.pr_comp (P := hoDiagram P) g d h) (hoCat.mk w)
  exact (congrArg₂ (· ≫ ·) (e.trans e') hc).trans (comp_eqToHom_comp_eqToHom _ _ _)

/-- The parts of the class of an edge are the classes of its parts: edges out of an image. -/
theorem exists_partFrom_homOfEdge (a : ((P.obj (2 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌)
    (hs : edgeSource _ a = (P.obj (2 : ℕ)).objZero (objMap (P.map g) w))
    (ht : edgeTarget _ a = (P.obj (2 : ℕ)).objZero x)
    (d : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) {p : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (h : g ≫ d = p) : ∃ hs' ht', partFrom (P := hoDiagram P) (W := hoCat.mk w)
      (B := hoCat.mk x) (hoCat.homOfEdge a hs ht) d h =
        hoCat.homOfEdge (x := objMap (P.map p) w) (y := objMap (P.map d) x)
          (push (P.map d) a) hs' ht' := by
  obtain ⟨hs', ht', e⟩ := hoCat.exists_map_homOfEdge_eq (P.map d) a hs ht
  have hy : objMap (P.map d) (objMap (P.map g) w) = objMap (P.map p) w := by
    rw [← h, P.map_comp]
    rfl
  refine ⟨hy ▸ hs', ht', ?_⟩
  have e' := hoCat.homOfEdge_eq_eqToHom_comp _ hy rfl _ hs' ht' (hy ▸ hs') ht'
  rw [eqToHom_refl, Category.comp_id] at e'
  have hc := eqToIso_app_hom (SegalDiagram.pr_comp (P := hoDiagram P) g d h) (hoCat.mk w)
  exact (congrArg₂ (· ≫ ·) hc (e.trans e')).trans (eqToHom_comp_eqToHom_comp _ _ _)

end Class

/-- The classes of the short sides of a triangle with invertible long side compose to an
isomorphism. -/
theorem isIso_homOfEdge_comp_of_triangle {X : NUpleSimplicialSpace.{0} (0 + 1)}
    (hX : IsSegalSpace X.zeroSlice) {x y z : X.Obj} (u v : (X.zeroSlice _⦋1⦌) _⦋0⦌)
    (hu : edgeSource _ u = X.objZero x) (hu' : edgeTarget _ u = X.objZero y)
    (hv : edgeSource _ v = X.objZero y) (hv' : edgeTarget _ v = X.objZero z)
    (h : ∃ t : (X.zeroSlice _⦋2⦌) _⦋0⦌, (X.zeroSlice.δ 2).app (op ⦋0⦌) t = u ∧
      (X.zeroSlice.δ 0).app (op ⦋0⦌) t = v ∧ IsStrand _ ((X.zeroSlice.δ 1).app (op ⦋0⦌) t)) :
    IsIso (hoCat.homOfEdge u hu hu' ≫ hoCat.homOfEdge v hv hv') := by
  obtain ⟨t, rfl, rfl, ht⟩ := h
  rw [hoCat.homOfEdge_comp_of_triangle X t ((edgeSource_δ _ t 2).symm.trans hu)
    ((edgeTarget_δ _ t 2).symm.trans hu') ((edgeTarget_δ _ t 0).symm.trans hv')]
  exact (GammaLine.isIso_homOfEdge_iff hX _ _ _).2 (ht.isInvertible hX)

/-- An object that comes from the value at `⟨0⟩` is a unit of the homotopy category. -/
theorem nonempty_unitObj_iso (hP : IsSymmetricMonoidal P) {y : (P.obj (1 : ℕ)).Obj}
    (h : ∃ e, (P.obj (1 : ℕ)).objZero y = push (P.map gammaFromZero) e) :
    Nonempty ((segalDiagram_hoDiagram hP).unitObj ≅ hoCat.mk y) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e, rfl⟩ := (P.obj (0 : ℕ)).bijective_objZero.2 e
  obtain rfl : y = objMap (P.map gammaFromZero) e :=
    (P.obj (1 : ℕ)).bijective_objZero.1 (he.trans (zeroSliceHom_objZero _ _))
  exact ⟨(gammaPr (hoDiagram P) gammaFromZero).mapIso
    ((segalDiagram_hoDiagram hP).zeroIso _ (hoCat.mk e))⟩

/-- **Two zigzags with the same cup make the object at the cup dualizable.** Of the four places
`a`, `b`, `c`, `d` of the object `w` over `⟨m⟩` the cup joins `b` and `c`, the first cap `a` and `b`
and the second cap `c` and `d`. -/
theorem isDualizable_of_isZigzag (hP : IsSymmetricMonoidal P)
    {a b c d ab bc cd r r' : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (sab : GammaSplit a b ab)
    (sbc : GammaSplit b c bc) (scd : GammaSplit c d cd) (sl : GammaSplit ab c r)
    (sr : GammaSplit a bc r) (sl' : GammaSplit bc d r') (sr' : GammaSplit b cd r')
    {w : ((P.obj m).zeroSlice _⦋0⦌) _⦋0⦌} {f g f' g' : ((P.obj (2 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌}
    (h : IsZigzag P w sr.map sl.map 0 f g) (h' : IsZigzag P w sl'.map sr'.map 1 f' g')
    (hcup : push (P.map (SegalGamma.segalMorphism 2 1)) f =
      push (P.map (SegalGamma.segalMorphism 2 0)) f')
    {z : (P.obj (1 : ℕ)).Obj} (hz : (P.obj (1 : ℕ)).objZero z = push (P.map b) w) :
    IsDualizable hP z := by
  have hS := segalDiagram_hoDiagram hP
  let := hS.monoidalCategory
  have hseg := isSegalSpace_zeroSlice_of_isNFoldSegal (hP.1 (1 : ℕ))
  have inj := (P.obj (1 : ℕ)).bijective_objZero.1
  obtain ⟨w, rfl⟩ := (P.obj m).bijective_objZero.2 w
  obtain rfl : z = objMap (P.map b) w := inj (hz.trans (zeroSliceHom_objZero _ _))
  obtain ⟨x, hx⟩ := (P.obj (2 : ℕ)).bijective_objZero.2 (edgeSource _ f)
  obtain ⟨x', hx'⟩ := (P.obj (2 : ℕ)).bijective_objZero.2 (edgeSource _ f')
  obtain ⟨y, hy⟩ := (P.obj (2 : ℕ)).bijective_objZero.2 (edgeTarget _ g)
  obtain ⟨y', hy'⟩ := (P.obj (2 : ℕ)).bijective_objZero.2 (edgeTarget _ g')
  have hf := h.target_eq.trans (zeroSliceHom_objZero _ _)
  have hf' := h'.target_eq.trans (zeroSliceHom_objZero _ _)
  have hg := h.source_eq.trans (zeroSliceHom_objZero _ _)
  have hg' := h'.source_eq.trans (zeroSliceHom_objZero _ _)
  -- the parts and the folds of the four classes
  obtain ⟨_, _, e₀⟩ := exists_partInto_homOfEdge f hx.symm hf _ sr.fst_eq
  obtain ⟨ks, kt, e₁⟩ := exists_partInto_homOfEdge f hx.symm hf _ sr.snd_eq
  obtain ⟨_, _, e₂⟩ := exists_partInto_homOfEdge f hx.symm hf _ sr.fold_eq
  obtain ⟨ks', kt', e₀'⟩ := exists_partInto_homOfEdge f' hx'.symm hf' _ sl'.fst_eq
  obtain ⟨_, _, e₁'⟩ := exists_partInto_homOfEdge f' hx'.symm hf' _ sl'.snd_eq
  obtain ⟨_, _, e₂'⟩ := exists_partInto_homOfEdge f' hx'.symm hf' _ sl'.fold_eq
  obtain ⟨_, it, d₀⟩ := exists_partFrom_homOfEdge g hg hy.symm _ sl.fst_eq
  obtain ⟨_, _, d₁⟩ := exists_partFrom_homOfEdge g hg hy.symm _ sl.snd_eq
  obtain ⟨_, _, d₂⟩ := exists_partFrom_homOfEdge g hg hy.symm _ sl.fold_eq
  obtain ⟨_, _, d₀'⟩ := exists_partFrom_homOfEdge g' hg' hy'.symm _ sr'.fst_eq
  obtain ⟨_, it', d₁'⟩ := exists_partFrom_homOfEdge g' hg' hy'.symm _ sr'.snd_eq
  obtain ⟨_, _, d₂'⟩ := exists_partFrom_homOfEdge g' hg' hy'.symm _ sr'.fold_eq
  have hxx : objMap (P.map (SegalGamma.segalMorphism 2 1)) x =
      objMap (P.map (SegalGamma.segalMorphism 2 0)) x' :=
    inj (ks.symm.trans ((congrArg _ hcup).trans ks'))
  obtain ⟨i⟩ := nonempty_unitObj_iso hP (h.exists_source.imp fun _ he => ks.symm.trans he)
  obtain ⟨j⟩ := nonempty_unitObj_iso hP (h.exists_target.imp fun _ he => it.symm.trans he)
  obtain ⟨j'⟩ := nonempty_unitObj_iso hP (h'.exists_target.imp fun _ he => it'.symm.trans he)
  have key := nonempty_exactPairing_of_zigzags hS (W := hoCat.mk w) sab sbc scd sl sr sl' sr'
    (A := hoCat.mk x) (B := hoCat.mk y) (A' := hoCat.mk x') (B' := hoCat.mk y')
    (hoCat.homOfEdge f hx.symm hf) (hoCat.homOfEdge g hg hy.symm)
    (hoCat.homOfEdge f' hx'.symm hf') (hoCat.homOfEdge g' hg' hy'.symm)
    ?_ ?_ ?_ ?_ ?_ ?_ i (i ≪≫ eqToIso (congrArg hoCat.mk hxx)) ?_ j.symm j'.symm
  · exact (isDualizable_iff_hasRightDual hP _).2
      ⟨@HasRightDual.mk (hoCat (P.obj (1 : ℕ))) _ hS.monoidalCategory _ _ key.some⟩
  · exact e₀ ▸ (GammaLine.isIso_homOfEdge_iff hseg _ _ _).2 (h.isStrand_fst.isInvertible hseg)
  · exact d₁ ▸ (GammaLine.isIso_homOfEdge_iff hseg _ _ _).2 (h.isStrand_snd.isInvertible hseg)
  · exact (congrArg₂ (· ≫ ·) e₂ d₂) ▸
      isIso_homOfEdge_comp_of_triangle hseg _ _ _ _ _ _ h.exists_triangle
  · exact e₁' ▸ (GammaLine.isIso_homOfEdge_iff hseg _ _ _).2 (h'.isStrand_fst.isInvertible hseg)
  · exact d₀' ▸ (GammaLine.isIso_homOfEdge_iff hseg _ _ _).2 (h'.isStrand_snd.isInvertible hseg)
  · exact (congrArg₂ (· ≫ ·) e₂' d₂') ▸
      isIso_homOfEdge_comp_of_triangle hseg _ _ _ _ _ _ h'.exists_triangle
  · have q := hoCat.homOfEdge_eq_eqToHom_comp _ hxx rfl _ ks kt (hxx ▸ ks) kt
    rw [eqToHom_refl, Category.comp_id, hoCat.homOfEdge_congr _ hcup _ _ ks' kt'] at q
    refine (congrArg (i.hom ≫ ·) (e₁.trans q)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (_ ≫ ·) e₀'.symm)

/-- **A symmetric monoidal Segal space that receives zigzags has duals.** Let `F` be a map to it
from a `Γ`-object `Q` such that every object is equivalent to the image of the second of four places
of an object of `Q`, at which a cup of the second and third place begins two zigzags: one with a cap
of the first and second place, and one with a cap of the third and fourth. -/
theorem hasDuals_of_isZigzag (F : Q ⟶ P) (hP : IsSymmetricMonoidal P)
    (h : ∀ z : (P.obj (1 : ℕ)).Obj, ∃ (x : (Q.obj (1 : ℕ)).Obj)
      (w : ((Q.obj (4 : ℕ)).zeroSlice _⦋0⦌) _⦋0⦌)
      (f g f' g' : ((Q.obj (2 : ℕ)).zeroSlice _⦋1⦌) _⦋0⦌),
      Nonempty (hoCat.mk (objMap (F.app (1 : ℕ)) x) ≅ hoCat.mk z) ∧
      (Q.obj (1 : ℕ)).objZero x = push (Q.map (SegalGamma.segalMorphism 4 1)) w ∧
      IsZigzag Q w (SegalGamma.ofFun ![1, 2, 2, 0]) (SegalGamma.ofFun ![1, 1, 2, 0]) 0 f g ∧
      IsZigzag Q w (SegalGamma.ofFun ![0, 1, 1, 2]) (SegalGamma.ofFun ![0, 1, 2, 2]) 1 f' g' ∧
      push (Q.map (SegalGamma.segalMorphism 2 1)) f =
        push (Q.map (SegalGamma.segalMorphism 2 0)) f') :
    HasDuals P := by
  rw [hasDuals_iff_forall_isDualizable hP]
  intro z
  obtain ⟨x, w, f, g, f', g', ⟨i⟩, hx, hfg, hfg', hcup⟩ := h z
  let _ := (hoSymmMonoidal hP).1
  refine (nonempty_hasRightDual_congr (C := hoCat (P.obj (1 : ℕ))) i).1 ?_
  refine isDualizable_of_isZigzag hP (a := SegalGamma.segalMorphism 4 0)
    (b := SegalGamma.segalMorphism 4 1) (c := SegalGamma.segalMorphism 4 2)
    (d := SegalGamma.segalMorphism 4 3) (ab := SegalGamma.ofFun ![1, 1, 0, 0])
    (bc := SegalGamma.ofFun ![0, 1, 1, 0]) (cd := SegalGamma.ofFun ![0, 0, 1, 1])
    (r := SegalGamma.ofFun ![1, 1, 1, 0]) (r' := SegalGamma.ofFun ![0, 1, 1, 1])
    ⟨SegalGamma.ofFun ![1, 2, 0, 0], ?_, ?_, ?_⟩ ⟨SegalGamma.ofFun ![0, 1, 2, 0], ?_, ?_, ?_⟩
    ⟨SegalGamma.ofFun ![0, 0, 1, 2], ?_, ?_, ?_⟩ ⟨SegalGamma.ofFun ![1, 1, 2, 0], ?_, ?_, ?_⟩
    ⟨SegalGamma.ofFun ![1, 2, 2, 0], ?_, ?_, ?_⟩ ⟨SegalGamma.ofFun ![0, 1, 1, 2], ?_, ?_, ?_⟩
    ⟨SegalGamma.ofFun ![0, 1, 2, 2], ?_, ?_, ?_⟩ (hfg.map F) (hfg'.map F) ?_ ?_
  rotate_right 2
  · rw [← push_naturality, hcup, push_naturality]
  · rw [← push_naturality, ← hx]
    exact (zeroSliceHom_objZero _ _).symm
  all_goals exact SegalGamma.hom_ext (by decide)

end AdditionalLemmas
