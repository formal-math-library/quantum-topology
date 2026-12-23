import Canon.Lemmas.FurtherTheory.StolzTeichner.Coordinates

/-!
# Morphisms of superdomains given by smooth maps

A smooth map of open sets of Euclidean spaces and a linear map of the odd coordinates give a
morphism of superdomains.

## Main definitions

* `FurtherTheory.CSManifold.domainMap l b hb`: the morphism given by the smooth map `b` and the
  linear map `l`.
* `FurtherTheory.CSManifold.pointMap x l`: its case of a point with odd coordinates.

## Main results

* `FurtherTheory.CSManifold.hom_ext`: morphisms into a superdomain that agree on the coordinates are
  equal.
* `FurtherTheory.CSManifold.existsUnique_factor`: a morphism into a superdomain with values in an
  open subset comes from a unique morphism into the superdomain over this subset.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory.CSManifold

open Supermanifold (openImage openImage_mono)

theorem Hom.onGlobal_comp {L M N : CSManifold.{u}} (g : Hom M N) (f : Hom L M)
    (a : N.functions ⊤) : (g.comp f).onGlobal a = f.onGlobal (g.onGlobal a) := by
  change L.restrict _ (f.pullback _ (g.pullback ⊤ a)) =
    L.restrict _ (f.pullback ⊤ (M.restrict _ (g.pullback ⊤ a)))
  rw [f.pullback_restrict, L.restrict_restrict]

variable {m p q r : ℕ}

theorem map_involute (l : (Fin q → ℂ) →ₗ[ℂ] Fin r → ℂ) (a : ExteriorAlgebra ℂ (Fin q → ℂ)) :
    ExteriorAlgebra.map l (CliffordAlgebra.involute a) =
      CliffordAlgebra.involute (ExteriorAlgebra.map l a) := by
  refine DFunLike.congr_fun (f := (ExteriorAlgebra.map l).comp CliffordAlgebra.involute)
    (g := AlgHom.comp CliffordAlgebra.involute (ExteriorAlgebra.map l))
    (ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)) a
  change ExteriorAlgebra.map l (CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v)) =
    CliffordAlgebra.involute (ExteriorAlgebra.map l (ExteriorAlgebra.ι ℂ v))
  rw [ExteriorAlgebra.map_apply_ι]
  refine (congrArg _ (CliffordAlgebra.involute_ι v)).trans ?_
  exact (map_neg _ _).trans ((congrArg _ (ExteriorAlgebra.map_apply_ι l v)).trans
    (CliffordAlgebra.involute_ι (l v)).symm)

variable {V' : Opens (EuclideanSpace ℝ (Fin m))} {V : Opens (EuclideanSpace ℝ (Fin p))}

/-- The pullback of functions along a smooth map of open sets and a linear map of the odd
coordinates. -/
def compDomain (l : (Fin q → ℂ) →ₗ[ℂ] Fin r → ℂ) (b : V' → V)
    (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      fun y => (b y).1) :
    ComplexSuperalgebra.Hom (domainAlgebra p q V) (domainAlgebra m r V') where
  toAlgHom :=
    { toFun := fun f => ⟨fun y => ExteriorAlgebra.map l (f.1 (b y)), fun s =>
        (compSmooth b hb (applyForm (((grassmannBasis r).coord s).comp
          (ExteriorAlgebra.map l).toLinearMap) f)).2⟩
      map_one' := Subtype.ext (funext fun _ => map_one (ExteriorAlgebra.map l))
      map_mul' := fun _ _ => Subtype.ext (funext fun _ => map_mul (ExteriorAlgebra.map l) _ _)
      map_zero' := Subtype.ext (funext fun _ => map_zero (ExteriorAlgebra.map l))
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add (ExteriorAlgebra.map l) _ _)
      commutes' := fun c =>
        Subtype.ext (funext fun _ => AlgHom.commutes (ExteriorAlgebra.map l) c) }
  map_parity _ := Subtype.ext (funext fun _ => map_involute l _)

variable {W' : Opens (EuclideanSpace ℝ (Fin m))} {W : Opens (EuclideanSpace ℝ (Fin p))}

theorem mem_openImage {U : Opens W} (x : openImage U) : ∃ h : x.1 ∈ W, (⟨x.1, h⟩ : W) ∈ U := by
  obtain ⟨_, w, hw, rfl⟩ := x
  exact ⟨w.2, hw⟩

/-- The morphism of superdomains given by a smooth map of open sets and a linear map of the odd
coordinates. -/
def domainMap (l : (Fin q → ℂ) →ₗ[ℂ] Fin r → ℂ) (b : C(W', W))
    (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      fun y => (b y).1) : Hom (superDomain m r W') (superDomain p q W) where
  toContinuousMap := b
  pullback U := compDomain l (fun y : openImage (Opens.comap b U) =>
    ⟨(b ⟨y.1, (mem_openImage y).1⟩).1, _, (mem_openImage y).2, rfl⟩)
      (hb.comp (contMDiff_inclusion fun _ hx => (mem_openImage ⟨_, hx⟩).1))
  pullback_restrict _ _ := rfl

variable {T : CSManifold.{0}}

/-- The value of the pullback of an even coordinate is the coordinate of the image. -/
theorem hasValue_onGlobal (f : Hom T (superDomain p q W)) (i : Fin p) (t : T.space) :
    T.HasValue (f.onGlobal (evenCoord i)) t (((f t).1 i : ℝ) : ℂ) :=
  (hasValue_restrict_iff (U' := ⊤) _ trivial).2 ((hasValue_evenCoord (f t) i).pullback f)

/-- Morphisms into a superdomain that agree on the coordinates are equal. -/
theorem hom_ext {f g : Hom T (superDomain p q W)}
    (h : ∀ i, f.onGlobal (evenCoord i) = g.onGlobal (evenCoord i))
    (h' : ∀ j, f.onGlobal (oddCoord j) = g.onGlobal (oddCoord j)) : f = g :=
  (existsUnique_hom T (fun i => g.onGlobal (evenCoord i)) (fun j => g.onGlobal (oddCoord j))
    (fun i => by rw [← g.onGlobal.map_parity, parity_evenCoord])
    (fun j => by rw [← g.onGlobal.map_parity, parity_oddCoord, map_neg])
    fun t => ⟨(g t).1, (g t).2, fun i => hasValue_onGlobal g i t⟩).unique ⟨h, h'⟩
      ⟨fun _ => rfl, fun _ => rfl⟩

theorem domainMap_comp {n : ℕ} {W'' : Opens (EuclideanSpace ℝ (Fin n))} {b : C(W', W)}
    (hb : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      fun y => (b y).1) {b' : C(W'', W')}
    (hb' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞
      fun y => (b' y).1) {c : C(W'', W)}
    (hc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ∞
      fun y => (c y).1) (h : ∀ y, b (b' y) = c y) :
    (domainMap (q := q) .id b hb).comp (domainMap .id b' hb') = domainMap .id c hc := by
  refine hom_ext (fun i => ?_) fun j => ?_
  · rw [Hom.onGlobal_comp]
    refine Subtype.ext (funext fun x => ?_)
    refine (congrArg (ExteriorAlgebra.map _) (AlgHom.commutes (ExteriorAlgebra.map _) _)).trans ?_
    refine (AlgHom.commutes (ExteriorAlgebra.map _) _).trans (Eq.trans ?_
      (AlgHom.commutes (ExteriorAlgebra.map _) _).symm)
    exact congrArg (fun y : W => algebraMap ℂ (ExteriorAlgebra ℂ (Fin q → ℂ)) (y.1 i : ℝ))
      (h ⟨x.1, (mem_openImage x).1⟩)
  · rw [Hom.onGlobal_comp]
    refine Subtype.ext (funext fun x => ?_)
    refine (congrArg (ExteriorAlgebra.map _) (ExteriorAlgebra.map_apply_ι _ _)).trans ?_
    exact (ExteriorAlgebra.map_apply_ι _ _).trans (ExteriorAlgebra.map_apply_ι _ _).symm

/-- The inclusion of the superdomain over a smaller open set. -/
def domainInclusion (q : ℕ) {W₁ W : Opens (EuclideanSpace ℝ (Fin p))} (h : W₁ ≤ W) :
    Hom (superDomain p q W₁) (superDomain p q W) :=
  domainMap .id ⟨Opens.inclusion h, continuous_inclusion h⟩ contMDiff_subtype_val

theorem domainInclusion_evenCoord {W₁ W : Opens (EuclideanSpace ℝ (Fin p))} (h : W₁ ≤ W)
    (i : Fin p) : (domainInclusion q h).onGlobal (evenCoord i) = evenCoord i :=
  Subtype.ext (funext fun _ => AlgHom.commutes (ExteriorAlgebra.map _) _)

theorem domainInclusion_oddCoord {W₁ W : Opens (EuclideanSpace ℝ (Fin p))} (h : W₁ ≤ W)
    (j : Fin q) : (domainInclusion q h).onGlobal (oddCoord j) = oddCoord j :=
  Subtype.ext (funext fun _ => ExteriorAlgebra.map_apply_ι _ _)

/-- A morphism with values in an open subset of a superdomain comes from a unique morphism into the
superdomain over this subset. -/
theorem existsUnique_factor {W₁ : Opens (EuclideanSpace ℝ (Fin p))} (hW : W₁ ≤ W)
    (g : Hom T (superDomain p q W)) (hg : ∀ t, (g t).1 ∈ W₁) :
    ∃! h : Hom T (superDomain p q W₁), (domainInclusion q hW).comp h = g := by
  obtain ⟨h, ⟨he, ho⟩, -⟩ := existsUnique_hom (W := W₁) T (fun i => g.onGlobal (evenCoord i))
    (fun j => g.onGlobal (oddCoord j))
    (fun i => by rw [← g.onGlobal.map_parity, parity_evenCoord])
    (fun j => by rw [← g.onGlobal.map_parity, parity_oddCoord, map_neg])
    fun t => ⟨(g t).1, hg t, fun i => hasValue_onGlobal g i t⟩
  have hi : ∀ (h : Hom T (superDomain p q W₁)) i,
      ((domainInclusion q hW).comp h).onGlobal (evenCoord i) = h.onGlobal (evenCoord i) :=
    fun h i => (Hom.onGlobal_comp _ _ _).trans (congrArg _ (domainInclusion_evenCoord hW i))
  have hj : ∀ (h : Hom T (superDomain p q W₁)) j,
      ((domainInclusion q hW).comp h).onGlobal (oddCoord j) = h.onGlobal (oddCoord j) :=
    fun h j => (Hom.onGlobal_comp _ _ _).trans (congrArg _ (domainInclusion_oddCoord hW j))
  refine ⟨h, hom_ext (fun i => (hi h i).trans (he i)) fun j => (hj h j).trans (ho j),
    fun h' hh => hom_ext (fun i => ?_) fun j => ?_⟩
  · rw [← hi h', hh, he]
  · rw [← hj h', hh, ho]

/-- The point with `n` odd coordinates. -/
abbrev superPoint (n : ℕ) : CSManifold.{0} :=
  superDomain 0 n (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))

/-- The morphism from a point with odd coordinates that is given by a point and a linear map of the
odd coordinates. -/
def pointMap {n m r : ℕ} {W : Opens (EuclideanSpace ℝ (Fin m))} (x : W)
    (l : (Fin r → ℂ) →ₗ[ℂ] Fin n → ℂ) : Hom (superPoint n) (superDomain m r W) :=
  domainMap l (.const _ x) (contMDiff_const (c := x.1))

theorem pointMap_oddCoord {n m r : ℕ} {W : Opens (EuclideanSpace ℝ (Fin m))} (x : W)
    (l : (Fin r → ℂ) →ₗ[ℂ] Fin n → ℂ) (j : Fin r) (t) :
    ((pointMap x l).onGlobal (oddCoord j)).1 t = ExteriorAlgebra.ι ℂ (l (Pi.single j 1)) :=
  ExteriorAlgebra.map_apply_ι l _

end FurtherTheory.CSManifold

end
