import Canon.InfinityCat.SimplicialSubcategory
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.StrictPushoutSquare
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.CoherentStrictPushout
import Canon.Lemmas.InfinityCat.PrLDuality.NerveTrivialFibration
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.SSet.Anodyne

/-!
# A commutative square of simplicial sets beside the Kan complexes

For a commutative square of simplicial sets, the four corners and all Kan complexes span a
simplicial category: between two corners there are only the maps of the square, from a corner to
a Kan complex all simplices of the function complex, and nothing back.  All its mapping objects
are Kan complexes, whether the corners are Kan complexes or not, and a square that is a pushout
of two monomorphisms is a pushout square of its coherent nerve (Lurie, *Higher topos theory*,
Theorem 4.2.4.1).  A map of squares by anodyne extensions gives a trivial fibration between the
coherent nerves.

## Main definitions and results

* `FoundationalLemmas.SigmaInfinity.cornersCategory`: the simplicial category.
* `FoundationalLemmas.SigmaInfinity.exists_isPushoutSquare_cornersNerve`: the pushout square.
* `FoundationalLemmas.SigmaInfinity.cornersRestriction`, with
  `FoundationalLemmas.SigmaInfinity.trivialFibrations_cornersRestriction`: the trivial fibration.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen CoherentNerve

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

attribute [local instance 2000] Preorder.smallCategory

/-- Composition with a map of simplicial sets is restriction of function complexes. -/
theorem sPrecomp_eq_pre {A B : SSet.{u}} (f : A ⟶ B) (K : SSet.{u}) :
    sPrecomp f K = (MonoidalClosed.pre f).app K := by
  ext d x
  refine Functor.functorHom_ext fun c g => ?_
  ext a
  change x.app c g (f.app c a) = _
  exact (congrArg (fun h => x.app c h (f.app c a)) (Category.comp_id g).symm).trans rfl

variable (T : Fin 2 × Fin 2 ⥤ SSet.{u})

/-- The corners of a square and the Kan complexes. -/
abbrev CornerObject : Type (u + 1) := (Fin 2 × Fin 2) ⊕ InfinityCat.Kan.{u}

/-- The underlying simplicial set of a corner or a Kan complex. -/
abbrev cornerObj (x : CornerObject.{u}) : SSet.{u} :=
  match x with
  | .inl c => T.obj c
  | .inr K => K.obj

/-- The maps of the square between two corners, all maps from a corner or a Kan complex to a Kan
complex, and none back. -/
def cornerHom (x y : CornerObject.{u}) : (sHom (cornerObj T x) (cornerObj T y)).Subcomplex :=
  match x, y with
  | .inl c, .inl c' =>
    { obj := fun d => {s | ∃ h : c ≤ c', s = constSimplex (T.map (homOfLE h)) d}
      map := by
        rintro d d' θ _ ⟨h, rfl⟩
        exact ⟨h, map_constSimplex _ θ⟩ }
  | .inl _, .inr _ => ⊤
  | .inr _, .inr _ => ⊤
  | .inr _, .inl _ => ⊥

/-- The simplicial category of the corners of a square and the Kan complexes. -/
def cornersCategory : InfinityCat.SimplicialSubcategory SSet.{u} CornerObject.{u} where
  obj := cornerObj T
  hom := cornerHom T
  id_mem x := by
    rcases x with c | K
    · refine ⟨le_rfl, ?_⟩
      refine ((constSimplex_zero _).trans (congrArg (homEquiv' _ _) ?_)).symm
      exact (congrArg T.map (Subsingleton.elim _ _)).trans (T.map_id c)
    · trivial
  comp_mem {x y z d a b} ha hb := by
    rcases x with c | K <;> rcases y with c' | K' <;> rcases z with c'' | K''
    · obtain ⟨h, rfl⟩ := ha
      obtain ⟨h', rfl⟩ := hb
      exact ⟨h.trans h', (sHomComp_constSimplex _ _ d).trans (congrArg (constSimplex · d)
        ((T.map_comp _ _).symm.trans (congrArg T.map (Subsingleton.elim _ _))))⟩
    all_goals trivial

/-- The maps between corners form at most one simplex in each dimension. -/
theorem subsingleton_cornerHom (c c' : Fin 2 × Fin 2) (d : SimplexCategoryᵒᵖ) :
    Subsingleton ((cornerHom T (.inl c) (.inl c') : SSet.{u}).obj d) :=
  ⟨fun ⟨_, _, h⟩ ⟨_, _, h'⟩ => Subtype.ext (h.trans h'.symm)⟩

/-- A map between simplicial sets with at most one simplex in each dimension is a Kan
fibration. -/
theorem fibration_of_subsingleton {X Y : SSet.{u}} (p : X ⟶ Y) [∀ d, Subsingleton (X.obj d)]
    [∀ d, Subsingleton (Y.obj d)] : Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [J, MorphismProperty.iSup_iff, MorphismProperty.ofHoms_iff] at hj
  obtain ⟨n, i, hji⟩ := hj
  obtain rfl : A = Λ[n + 1, i] := congrArg Comma.left hji
  obtain rfl : B = Δ[n + 1] := congrArg Comma.right hji
  obtain ⟨k, hk⟩ := exists_ne i
  refine ⟨fun {a b} sq => ?_⟩
  let x : X _⦋0⦌ := a.app _ ((horn.ι i k hk).app _ (stdSimplex.obj₀Equiv.symm 0))
  exact ⟨⟨{ l := SSet.const x
            fac_left := by ext d z; exact Subsingleton.elim _ _
            fac_right := by ext d z; exact Subsingleton.elim _ _ }⟩⟩

/-- A simplicial set with at most one simplex in each dimension is a Kan complex. -/
theorem kanComplex_of_subsingleton {X : SSet.{u}} [∀ d, Subsingleton (X.obj d)] :
    SSet.KanComplex X := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  obtain ⟨k, hk⟩ := exists_ne i
  exact ⟨SSet.const ((f k hk).app _ (SSet.const (stdSimplex.obj₀Equiv.symm 0) |>.app _
    (stdSimplex.obj₀Equiv.symm (0 : Fin 1)))), fun j hj => by ext d z; exact Subsingleton.elim _ _⟩

/-- All mapping objects are Kan complexes. -/
instance kanComplex_cornersHom (x y : (cornersCategory T).Obj) : SSet.KanComplex (sHom x y) := by
  rcases x with c | K <;> rcases y with c' | K'
  · have := subsingleton_cornerHom T c c'
    exact kanComplex_of_subsingleton (X := (cornerHom T (.inl c) (.inl c') : SSet.{u}))
  · have := K'.property
    have : SSet.KanComplex (sHom (T.obj c) K'.obj) :=
      inferInstanceAs (SSet.KanComplex ((ihom (T.obj c)).obj K'.obj))
    have : Fibration (Subcomplex.topIso (sHom (T.obj c) K'.obj)).hom :=
      (HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.of_isIso _ _)
    have h := CobordismProgram.kanComplex_of_fibration
      (Subcomplex.topIso (sHom (T.obj c) K'.obj)).hom
    exact h
  · have : ∀ d, Subsingleton
        ((cornerHom T (.inr K) (.inl c') : SSet.{u}).obj d) := fun d => ⟨fun a => a.2.elim⟩
    exact kanComplex_of_subsingleton (X := (cornerHom T (.inr K) (.inl c') : SSet.{u}))
  · have := K'.property
    have : SSet.KanComplex (sHom K.obj K'.obj) :=
      inferInstanceAs (SSet.KanComplex ((ihom K.obj).obj K'.obj))
    have : Fibration (Subcomplex.topIso (sHom K.obj K'.obj)).hom :=
      (HomotopicalAlgebra.fibration_iff _).2 (MorphismProperty.of_isIso _ _)
    have h := CobordismProgram.kanComplex_of_fibration
      (Subcomplex.topIso (sHom K.obj K'.obj)).hom
    exact h

/-- A corner as an object. -/
abbrev corner (c : Fin 2 × Fin 2) : (cornersCategory T).Obj := Sum.inl c

/-- A map of the square as a map of the simplicial category. -/
def cornerArrow {c c' : Fin 2 × Fin 2} (h : c ≤ c') : corner T c ⟶ corner T c' :=
  ⟨T.map (homOfLE h), h, (constSimplex_zero _).symm⟩

/-- Composition with a map out of the first corner is a Kan fibration. -/
theorem fibration_sPrecomp_cornerArrow {c c' : Fin 2 × Fin 2} (h : c ≤ c')
    [Mono (T.map (homOfLE h))] (y : (cornersCategory T).Obj) :
    Fibration (sPrecomp (cornerArrow T h) y) := by
  rcases y with e | K
  · have := subsingleton_cornerHom T c e
    have := subsingleton_cornerHom T c' e
    exact fibration_of_subsingleton (X := (cornerHom T (.inl c') (.inl e) : SSet.{u}))
      (Y := (cornerHom T (.inl c) (.inl e) : SSet.{u})) _
  · have := K.property
    have := HigherCat.fibration_pre_app (T.map (homOfLE h)) K.obj
    refine (fibrations SSet.{u}).arrow_mk_iso_iff (Arrow.isoMk
      (Subcomplex.topIso (sHom (T.obj c') K.obj)) (Subcomplex.topIso (sHom (T.obj c) K.obj)) ?_)
      |>.2 ((fibration_iff _).1 this) |> (fibration_iff _).2
    rw [← sPrecomp_eq_pre]
    rfl

/-- **A pushout of two monomorphisms is a pushout square of the coherent nerve.** -/
theorem exists_isPushoutSquare_cornersNerve [Mono (cornerMap T (0, 0) (0, 1))]
    [Mono (cornerMap T (0, 0) (1, 0))]
    (hT : IsPushout (cornerMap T (0, 0) (0, 1)) (cornerMap T (0, 0) (1, 0))
      (cornerMap T (0, 1) (1, 1)) (cornerMap T (1, 0) (1, 1))) :
    ∃ s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ SimplicialNerve (cornersCategory T).Obj,
      IsPushoutSquare ((unitSquareTriangle 0 1).map s) ((unitSquareTriangle 1 0).map s) ∧
        s.app _ (unitSquareVertex 0 0) = vertexOf (corner T (0, 0)) ∧
        s.app _ (unitSquareVertex 1 0) = vertexOf (corner T (1, 0)) ∧
        s.app _ (unitSquareVertex 0 1) = vertexOf (corner T (0, 1)) ∧
        s.app _ (unitSquareVertex 1 1) = vertexOf (corner T (1, 1)) := by
  let fa := cornerArrow T (c := (0, 0)) (c' := (0, 1)) (by decide)
  let fb := cornerArrow T (c := (0, 0)) (c' := (1, 0)) (by decide)
  have : ∀ y, Fibration (sPrecomp fa y) := fibration_sPrecomp_cornerArrow T _
  have : ∀ y, Fibration (sPrecomp fb y) := fibration_sPrecomp_cornerArrow T _
  refine exists_isPushoutSquare_of_strictPushout (fa := fa) (fb := fb)
    (cornerArrow T (c := (0, 1)) (c' := (1, 1)) (by decide))
    (cornerArrow T (c := (1, 0)) (c' := (1, 1)) (by decide)) (Subtype.ext hT.w)
    fun y d wa wb e => ?_
  rcases y with c | K
  · have hc : (1, 1) ≤ c := by
      obtain ⟨ha, -⟩ := wa.2
      obtain ⟨hb, -⟩ := wb.2
      exact ⟨hb.1, ha.2⟩
    exact ⟨⟨_, hc, rfl⟩, ⟨(subsingleton_cornerHom T _ _ d).elim _ _,
      (subsingleton_cornerHom T _ _ d).elim _ _⟩, fun x _ =>
        (subsingleton_cornerHom T _ _ d).elim _ _⟩
  · have h := (InfinityCat.isPullback_pre (C := K.obj) hT.flip).map
      ((evaluation _ (Type u)).obj d)
    have e' := congrArg Subtype.val e
    have ea := fun (z : (sHom (T.obj (0, 1)) K.obj).obj d) =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sPrecomp_eq_pre fa.1 K.obj) d) z).symm
    have eb := fun (z : (sHom (T.obj (1, 0)) K.obj).obj d) =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sPrecomp_eq_pre fb.1 K.obj) d) z).symm
    obtain ⟨x, hx₁, hx₂⟩ := Types.exists_of_isPullback h wa.1 wb.1
      ((ea _).trans (e'.trans (eb _).symm))
    have ei := fun (z : (sHom (T.obj (1, 1)) K.obj).obj d) =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sPrecomp_eq_pre
        (cornerMap T (0, 1) (1, 1)) K.obj) d) z)
    have ej := fun (z : (sHom (T.obj (1, 1)) K.obj).obj d) =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app (sPrecomp_eq_pre
        (cornerMap T (1, 0) (1, 1)) K.obj) d) z)
    refine ⟨⟨x, trivial⟩, ⟨Subtype.ext ((ei x).trans hx₁), Subtype.ext ((ej x).trans hx₂)⟩,
      fun x' hx' => Subtype.ext (Types.ext_of_isPullback h ?_ ?_)⟩
    · exact (ei _).symm.trans ((congrArg Subtype.val hx'.1).trans hx₁.symm)
    · exact (ej _).symm.trans ((congrArg Subtype.val hx'.2).trans hx₂.symm)

variable {T} {T' : Fin 2 × Fin 2 ⥤ SSet.{u}} (τ : T ⟶ T')

/-- The map of mapping objects of the restriction along a map of squares. -/
def cornersRestrictionMap (x y : CornerObject.{u}) :
    (cornerHom T' x y : SSet.{u}) ⟶ (cornerHom T x y : SSet.{u}) :=
  match x, y with
  | .inl c, .inl c' =>
    { app := fun d => ↾fun s => ⟨constSimplex (T.map (homOfLE s.2.choose)) d, s.2.choose, rfl⟩
      naturality := fun d d' θ => by
        ext s
        exact (subsingleton_cornerHom T c c' d').elim _ _ }
  | .inl c, .inr K => (cornerHom T' (.inl c) (.inr K)).ι ≫ sPrecomp (τ.app c) K.obj ≫
      (Subcomplex.topIso _).inv
  | .inr K, .inr K' => (cornerHom T' (.inr K) (.inr K')).ι ≫ (Subcomplex.topIso _).inv
  | .inr _, .inl _ =>
    { app := fun d => ↾fun s => s.2.elim
      naturality := fun d d' θ => by
        ext s
        exact s.2.elim }

/-- Restriction along a map of squares, as a functor of simplicial categories. -/
def cornersRestriction :
    EnrichedFunctor SSet.{u} (cornersCategory T').Obj (cornersCategory T).Obj where
  obj x := x
  map := cornersRestrictionMap τ
  map_id x := by
    ext d ⟨⟩
    rcases x with c | K
    · exact (subsingleton_cornerHom T c c d).elim _ _
    · exact Subtype.ext rfl
  map_comp x y z := by
    ext d ⟨a, b⟩
    rcases x with c | K <;> rcases y with c' | K' <;> rcases z with c'' | K''
    all_goals try exact (a.2 : False).elim
    all_goals try exact (b.2 : False).elim
    · exact (subsingleton_cornerHom T c c'' d).elim _ _
    · obtain ⟨a, h, rfl⟩ := a
      obtain ⟨b, hb⟩ := b
      refine Subtype.ext ?_
      change sComp (constSimplex (τ.app c) d) (sComp (constSimplex (T'.map (homOfLE h)) d) b) =
        sComp (constSimplex (T.map (homOfLE h)) d) (sComp (constSimplex (τ.app c') d) b)
      exact (sComp_assoc (C := SSet.{u}) _ _ _).symm.trans ((congrArg (fun w => sComp w b)
        ((CoherentNerve.sComp_constSimplex _ _ d).trans ((congrArg (constSimplex · d)
          (τ.naturality _).symm).trans (CoherentNerve.sComp_constSimplex _ _ d).symm))).trans
            (sComp_assoc (C := SSet.{u}) _ _ _))
    · exact Subtype.ext (sComp_assoc (C := SSet.{u}) _ _ _).symm
    · exact Subtype.ext rfl

/-- The isomorphism of the mapping objects between two corners of two squares. -/
theorem isIso_cornersRestrictionMap_corners (c c' : Fin 2 × Fin 2) :
    IsIso (cornersRestrictionMap τ (.inl c) (.inl c')) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  exact ⟨fun a b _ => (subsingleton_cornerHom T' c c' d).elim _ _,
    fun b => ⟨⟨_, b.2.choose, rfl⟩, (subsingleton_cornerHom T c c' d).elim _ _⟩⟩

/-- **Restriction along anodyne extensions of the corners is a trivial fibration of coherent
nerves.** -/
theorem trivialFibrations_cornersRestriction (hτ : ∀ c, anodyneExtensions (τ.app c)) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (mapOfEnriched (cornersRestriction τ)) := by
  refine rlp_monomorphisms_mapOfEnriched _ (fun x => ⟨x, rfl⟩) fun x y => ?_
  rcases x with c | K <;> rcases y with c' | K'
  · have : IsIso ((cornersRestriction τ).map (.inl c) (.inl c')) :=
      isIso_cornersRestrictionMap_corners τ c c'
    exact MorphismProperty.of_isIso _ _
  · have := K'.property
    have h := SSet.KanHomotopy.rlp_monomorphisms_pre (τ.app c) (hτ c) K'.obj
    rw [← sPrecomp_eq_pre] at h
    let e : Arrow.mk ((cornersRestriction τ).map (.inl c) (.inr K')) ≅
        Arrow.mk (sPrecomp (τ.app c) K'.obj) :=
      Arrow.isoMk (Subcomplex.topIso (sHom (T'.obj c) K'.obj))
        (Subcomplex.topIso (sHom (T.obj c) K'.obj)) rfl
    exact ((MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).2 h
  · have : IsIso ((cornersRestriction τ).map (.inr K) (.inl c')) := by
      change IsIso (cornersRestrictionMap τ (.inr K) (.inl c'))
      rw [NatTrans.isIso_iff_isIso_app]
      intro d
      rw [isIso_iff_bijective]
      exact ⟨fun a => a.2.elim, fun b => b.2.elim⟩
    exact MorphismProperty.of_isIso _ _
  · have : IsIso ((cornersRestriction τ).map (.inr K) (.inr K')) := by
      change IsIso ((⊤ : (sHom K.obj K'.obj).Subcomplex).ι ≫ (Subcomplex.topIso _).inv)
      infer_instance
    exact MorphismProperty.of_isIso _ _

end FoundationalLemmas.SigmaInfinity

end
