import Canon.LanglandsStatement.Satake.AmbientMaps
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.SubstitutionChart
import Canon.Lemmas.AlgebraicGeometry.OverProductChart

/-!
# Points and substitutions of the lattice ambient varieties

A family of matrices with invertible minors gives a point of the lattice ambient, and a family of
invertible matrices over a map of scalars gives a map of lattice ambients, `M ↦ M * C` on points.
The action and the projection of the jets are of this form.

## Main definitions

* `MatrixRealisation.ambientPoint`: the point of a family of matrices.
* `MatrixRealisation.ambientMap`: the map of a family of invertible matrices.
-/

open CategoryTheory Limits AlgebraicGeometry

universe u

noncomputable section

namespace LanglandsStatement

section Factor

variable (K : Type u) [CommRing K] (ι : Type u) [Fintype ι]

/-- The Grassmannian of one dimension in the disjoint union of all. -/
def latticeFactorι (d : Fin (Fintype.card ι + 1)) :
    Grassmannian.scheme K ι d ⟶ (latticeFactor K ι).left :=
  Sigma.ι (fun d : Fin (Fintype.card ι + 1) => (grassmannianScheme K ι d).left) d

theorem latticeFactorι_hom (d : Fin (Fintype.card ι + 1)) :
    latticeFactorι K ι d ≫ (latticeFactor K ι).hom = Grassmannian.toBase K ι d :=
  Sigma.ι_desc (fun d : Fin (Fintype.card ι + 1) => (grassmannianScheme K ι d).hom) d

instance (d : Fin (Fintype.card ι + 1)) : IsOpenImmersion (latticeFactorι K ι d) := by
  unfold latticeFactorι
  exact Scheme.IsLocallyDirected.instIsOpenImmersionι (Discrete.functor
    fun d : Fin (Fintype.card ι + 1) => Grassmannian.scheme K ι d) ⟨d⟩

theorem exists_latticeFactorι (y : (latticeFactor K ι).left) :
    ∃ (d : Fin (Fintype.card ι + 1)) (z : Grassmannian.scheme K ι d),
      latticeFactorι K ι d z = y :=
  (sigmaOpenCover.{u} fun d : Fin (Fintype.card ι + 1) => Grassmannian.scheme K ι d).exists_eq y

theorem latticeFactorι_eq {d d' : Fin (Fintype.card ι + 1)} {z : Grassmannian.scheme K ι d}
    {z' : Grassmannian.scheme K ι d'} (h : latticeFactorι K ι d z = latticeFactorι K ι d' z') :
    d = d' :=
  by_contra fun ne => (disjoint_opensRange_sigmaι
    (fun d : Fin (Fintype.card ι + 1) => Grassmannian.scheme K ι d) d d' ne).le_bot
      (x := latticeFactorι K ι d z) ⟨⟨z, rfl⟩, ⟨z', h.symm⟩⟩

variable {K ι} {K' : Type u} [CommRing K'] [DecidableEq ι]

theorem latticeFactorι_latticeFactorMap (φ : K →+* K') (C : Matrix ι ι K')
    (hC : ∃ D, C * D = 1) (d : Fin (Fintype.card ι + 1)) :
    latticeFactorι K' ι d ≫ (latticeFactorMap φ C hC).left =
      Grassmannian.substitution d.1 φ C hC ≫ latticeFactorι K ι d :=
  Sigma.ι_desc (fun d : Fin (Fintype.card ι + 1) => Grassmannian.substitution d.1 φ C hC ≫
    Sigma.ι (fun d : Fin (Fintype.card ι + 1) => (grassmannianScheme K ι d).left) d) d

omit [DecidableEq ι] in
theorem latticeFactor_hom_ext {Z : Scheme.{u}} {f g : (latticeFactor K ι).left ⟶ Z}
    (h : ∀ d, latticeFactorι K ι d ≫ f = latticeFactorι K ι d ≫ g) : f = g :=
  Sigma.hom_ext _ _ h

/-- Maps of one factor compose as matrices do. -/
theorem latticeFactorMap_comp {K'' : Type u} [CommRing K''] (φ : K →+* K') (C : Matrix ι ι K')
    (hC : ∃ E, C * E = 1) (ψ : K' →+* K'') (D : Matrix ι ι K'') (hD : ∃ E, D * E = 1)
    (h : ∃ E, D * C.map ψ * E = 1) :
    (latticeFactorMap ψ D hD).left ≫ (latticeFactorMap φ C hC).left =
      (latticeFactorMap (ψ.comp φ) (D * C.map ψ) h).left :=
  latticeFactor_hom_ext (K := K'') (ι := ι) fun d => by
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ (latticeFactorMap φ C hC).left)
      (latticeFactorι_latticeFactorMap ψ D hD d)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (Grassmannian.substitution d.1 ψ D hD ≫ ·)
      (latticeFactorι_latticeFactorMap φ C hC d)).trans ?_)
    rw [← Category.assoc, Grassmannian.substitution_comp φ C hC ψ D hD h]
    exact (latticeFactorι_latticeFactorMap (ψ.comp φ) _ h d).symm

/-- The identity matrix gives the identity of one factor. -/
theorem latticeFactorMap_one (h : ∃ E, (1 : Matrix ι ι K) * E = 1) :
    (latticeFactorMap (RingHom.id K) (1 : Matrix ι ι K) h).left = 𝟙 (latticeFactor K ι).left :=
  latticeFactor_hom_ext fun d => by
    refine (latticeFactorι_latticeFactorMap (RingHom.id K) _ h d).trans ?_
    rw [Grassmannian.substitution_one h, Category.id_comp, Category.comp_id]

/-- A point of one dimension goes to the point of that dimension of the product matrix. -/
theorem chartPoint_latticeFactorMap {R : Type u} [CommRing R] [Algebra K R] [Algebra K' R]
    {φ : K →+* K'} (hφ : (algebraMap K' R).comp φ = algebraMap K R) (C : Matrix ι ι K')
    (hC : ∃ D, C * D = 1) (d : Fin (Fintype.card ι + 1)) (M : Matrix (Fin d) ι R)
    (J J' : Fin d → ι) (h : IsUnit (M.submatrix id J).det)
    (h' : IsUnit ((M * C.map (algebraMap K' R)).submatrix id J').det) :
    (Grassmannian.chartPoint M J h ≫ latticeFactorι K' ι d) ≫ (latticeFactorMap φ C hC).left =
      Grassmannian.chartPoint (M * C.map (algebraMap K' R)) J' h' ≫ latticeFactorι K ι d := by
  refine (Category.assoc _ _ _).trans ((congrArg (Grassmannian.chartPoint M J h ≫ ·)
    (latticeFactorι_latticeFactorMap φ C hC d)).trans ?_)
  rw [← Category.assoc, Grassmannian.chartPoint_substitution hφ C hC M J h J' h']

end Factor

namespace MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)
  (N : ℕ)

/-- One dimension for every factor of the ambient. -/
abbrev AmbientDim : Type :=
  ∀ j : Fin ρ.count, Fin (Fintype.card (ρ.Slots j N) + 1)

/-- The projection of the ambient over a ring to one factor. -/
def ambientFactor (K : Type u) [CommRing K] (j : Fin ρ.count) :
    (ρ.latticeAmbient N K).left ⟶ (latticeFactor K (ρ.Slots j N)).left :=
  (Pi.π (fun j => latticeFactor K (ρ.Slots j N)) j).left

theorem ambientFactor_hom (K : Type u) [CommRing K] (j : Fin ρ.count) :
    ρ.ambientFactor N K j ≫ (latticeFactor K (ρ.Slots j N)).hom = (ρ.latticeAmbient N K).hom :=
  Over.w (Pi.π (fun j => latticeFactor K (ρ.Slots j N)) j)

theorem ambient_hom_ext {K : Type u} [CommRing K] {T : Scheme.{u}}
    {f g : T ⟶ (ρ.latticeAmbient N K).left}
    (w : f ≫ (ρ.latticeAmbient N K).hom = g ≫ (ρ.latticeAmbient N K).hom)
    (h : ∀ j, f ≫ ρ.ambientFactor N K j = g ≫ ρ.ambientFactor N K j) : f = g :=
  over_pi_hom_ext w h

section Point

variable {K : Type u} [CommRing K] {R : Type u} [CommRing R] [Algebra K R] {d : ρ.AmbientDim N}
  (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) R) (J : ∀ j, Fin (d j) → ρ.Slots j N)
  (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det)

/-- The point of the ambient given by a family of matrices with invertible minors: in each factor
the span of the rows. -/
def ambientPoint : Spec (CommRingCat.of R) ⟶ (ρ.latticeAmbient N K).left :=
  (Pi.lift fun j => (Over.homMk (Grassmannian.chartPoint (M j) (J j) (h j) ≫
      latticeFactorι K (ρ.Slots j N) (d j))
    ((Category.assoc _ _ _).trans ((congrArg (Grassmannian.chartPoint (M j) (J j) (h j) ≫ ·)
      (latticeFactorι_hom K (ρ.Slots j N) (d j))).trans (Grassmannian.point_toBase _ _ _ _))) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R))) ⟶
      latticeFactor K (ρ.Slots j N))).left

theorem ambientPoint_factor (j : Fin ρ.count) :
    ρ.ambientPoint N M J h ≫ ρ.ambientFactor N K j =
      Grassmannian.chartPoint (M j) (J j) (h j) ≫ latticeFactorι K (ρ.Slots j N) (d j) :=
  over_pi_lift_left _ j

theorem ambientPoint_hom :
    ρ.ambientPoint N M J h ≫ (ρ.latticeAmbient N K).hom =
      Spec.map (CommRingCat.ofHom (algebraMap K R)) :=
  Over.w (Pi.lift _)

/-- The point of a family of matrices is natural in maps of algebras. -/
theorem map_ambientPoint {S : Type u} [CommRing S] [Algebra K S] (f : R →ₐ[K] S)
    (h' : ∀ j, IsUnit (((M j).map f).submatrix id (J j)).det) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ρ.ambientPoint (K := K) N M J h =
      ρ.ambientPoint (K := K) N (fun j => (M j).map f) J h' := by
  refine ρ.ambient_hom_ext N ?_ fun j => ?_
  · rw [Category.assoc, ambientPoint_hom, ambientPoint_hom, ← Spec.map_comp]
    congr 1
    ext a
    exact f.commutes a
  · rw [Category.assoc, ambientPoint_factor, ambientPoint_factor, ← Category.assoc]
    congr 1
    exact Grassmannian.point_map f (M j) _ one_pos _

end Point

section Map

variable {K K' : Type u} [CommRing K] [CommRing K'] (φ : K →+* K')
  (C : ∀ j : Fin ρ.count, Matrix (ρ.Slots j N) (ρ.Slots j N) K') (hC : ∀ j, ∃ D, C j * D = 1)

/-- The map of ambients given by a map of scalars and a family of invertible matrices. -/
def ambientMap : (ρ.latticeAmbient N K').left ⟶ (ρ.latticeAmbient N K).left :=
  (Pi.lift fun j => (Over.map (Spec.map (CommRingCat.ofHom φ))).map (Pi.π _ j) ≫
    latticeFactorMap φ (C j) (hC j) :
      (Over.map (Spec.map (CommRingCat.ofHom φ))).obj (ρ.latticeAmbient N K') ⟶
        ρ.latticeAmbient N K).left

/-- The action of the jets is given by their matrices. -/
theorem ambientAction_left_eq_ambientMap :
    (ρ.ambientAction N).left = ρ.ambientMap N (algebraMap k (JetAlgebra k H (2 * N)))
      (fun j => ρ.jetMatrix j N) (fun j => ρ.jetMatrix_rightInverse j N) :=
  rfl

/-- The projection is given by identity matrices. -/
theorem ambientProjection_left_eq_ambientMap (A : Type u) [CommRing A] [Algebra k A] :
    (ρ.ambientProjection N A).left = ρ.ambientMap N (algebraMap k A) (fun _ => 1)
      (fun _ => ⟨1, one_mul 1⟩) :=
  rfl

variable {φ C} in
/-- Maps of ambients of equal scalars and matrices are equal. -/
theorem ambientMap_congr {φ' : K →+* K'} (hφ : φ = φ')
    {C' : ∀ j : Fin ρ.count, Matrix (ρ.Slots j N) (ρ.Slots j N) K'} (hC' : C = C')
    (h : ∀ j, ∃ D, C j * D = 1) (h' : ∀ j, ∃ D, C' j * D = 1) :
    ρ.ambientMap N φ C h = ρ.ambientMap N φ' C' h' := by
  subst hφ hC'
  rfl

theorem ambientMap_factor (j : Fin ρ.count) :
    ρ.ambientMap N φ C hC ≫ ρ.ambientFactor N K j =
      ρ.ambientFactor N K' j ≫ (latticeFactorMap φ (C j) (hC j)).left :=
  over_pi_lift_left _ j

theorem ambientMap_hom :
    ρ.ambientMap N φ C hC ≫ (ρ.latticeAmbient N K).hom =
      (ρ.latticeAmbient N K').hom ≫ Spec.map (CommRingCat.ofHom φ) :=
  Over.w (Pi.lift _)

/-- Maps of ambients compose as matrices do. -/
theorem ambientMap_comp {K'' : Type u} [CommRing K''] (ψ : K' →+* K'')
    (D : ∀ j : Fin ρ.count, Matrix (ρ.Slots j N) (ρ.Slots j N) K'')
    (hD : ∀ j, ∃ E, D j * E = 1) (h : ∀ j, ∃ E, D j * (C j).map ψ * E = 1) :
    ρ.ambientMap N ψ D hD ≫ ρ.ambientMap N φ C hC =
      ρ.ambientMap N (ψ.comp φ) (fun j => D j * (C j).map ψ) h := by
  refine ρ.ambient_hom_ext N ?_ fun j => ?_
  · rw [Category.assoc, ambientMap_hom, ← Category.assoc, ambientMap_hom, ambientMap_hom,
      Category.assoc, ← Spec.map_comp]
    rfl
  · rw [Category.assoc, ambientMap_factor, ambientMap_factor, ← Category.assoc, ambientMap_factor]
    refine (Category.assoc _ _ _).trans (congrArg (ρ.ambientFactor N K'' j ≫ ·) ?_)
    exact latticeFactorMap_comp φ (C j) (hC j) ψ (D j) (hD j) (h j)

/-- Identity matrices give the identity. -/
theorem ambientMap_one (h : ∀ j, ∃ E, (1 : Matrix (ρ.Slots j N) (ρ.Slots j N) K) * E = 1) :
    ρ.ambientMap N (RingHom.id K) (fun _ => 1) h = 𝟙 (ρ.latticeAmbient N K).left := by
  refine ρ.ambient_hom_ext N ?_ fun j => ?_
  · rw [ambientMap_hom, show CommRingCat.ofHom (RingHom.id K) = 𝟙 _ from rfl, Spec.map_id,
      Category.comp_id, Category.id_comp]
  · rw [ambientMap_factor, latticeFactorMap_one (h j), Category.id_comp]
    exact Category.comp_id _

/-- A map of ambients sends the point of `M` to the point of `M * C`. -/
theorem ambientPoint_ambientMap {R : Type u} [CommRing R] [Algebra K R] [Algebra K' R]
    (hφ : (algebraMap K' R).comp φ = algebraMap K R) {d : ρ.AmbientDim N}
    (M : ∀ j, Matrix (Fin (d j)) (ρ.Slots j N) R) (J J' : ∀ j, Fin (d j) → ρ.Slots j N)
    (h : ∀ j, IsUnit ((M j).submatrix id (J j)).det)
    (h' : ∀ j, IsUnit ((M j * (C j).map (algebraMap K' R)).submatrix id (J' j)).det) :
    ρ.ambientPoint (K := K') N M J h ≫ ρ.ambientMap N φ C hC =
      ρ.ambientPoint (K := K) N (fun j => M j * (C j).map (algebraMap K' R)) J' h' := by
  refine ρ.ambient_hom_ext N ?_ fun j => ?_
  · rw [Category.assoc, ambientMap_hom, ← Category.assoc, ambientPoint_hom, ambientPoint_hom,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ]
  · rw [Category.assoc, ambientMap_factor, ← Category.assoc, ambientPoint_factor,
      ambientPoint_factor]
    exact chartPoint_latticeFactorMap hφ (C j) (hC j) (d j) (M j) (J j) (J' j) (h j) (h' j)

end Map

end MatrixRealisation

end LanglandsStatement
