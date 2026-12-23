import Canon.Lemmas.GeometricCanonicalBasis.AdaptedMatrix
import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms

/-!
# Forgetting arrows of a graph

A representation of a graph restricts to the subgraph of the arrows outside a set `A`, and a flag
that it stabilises is stable under the restriction. The morphism between the varieties of
representations with a stable flag is, locally on the target, the projection of an affine space: its
coordinates are the entries of the matrices of the arrows in `A` in adapted bases.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω Ω' : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {m : ℕ}
  {ν : Fin m → I → ℕ} {T : Scheme.{u}}

/-- A flag is stable under a representation if the matrix of every arrow maps the flag at its start
into the flag at its end. -/
theorem isStableFlag_iff_mapsTo {x : T ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T} :
    IsStableFlag x V ↔ ∀ h, (V (out h)).MapsTo (V (inn h)) (pointMatrix x h) :=
  ⟨fun H h t r => H t r h, fun H t r h => H h t r⟩

variable (out inn k d) in
/-- The restriction of representations along a map of sets of arrows. -/
noncomputable def repForget (f : Ω' → Ω) :
    repSpace out inn k d ⟶ repSpace (out ∘ f) (inn ∘ f) k d :=
  AffineSpace.reindex (Sigma.map f fun _ => id) _

/-- The restriction of representations is a morphism over the field. -/
@[reassoc]
theorem repForget_over (f : Ω' → Ω) :
    repForget out inn k d f ≫ (repSpace (out ∘ f) (inn ∘ f) k d ↘ Spec (.of k)) =
      (repSpace out inn k d ↘ Spec (.of k)) :=
  AffineSpace.reindex_over _ _

/-- The matrices of a restricted representation are matrices of the representation. -/
theorem pointMatrix_comp_repForget (x : T ⟶ repSpace out inn k d) (f : Ω' → Ω) (h : Ω') :
    pointMatrix (x ≫ repForget out inn k d f) h = pointMatrix x (f h) := by
  ext a b
  refine (congrArg (fun φ => φ.hom (AffineSpace.coord _ ⟨h, a, b⟩)) (Scheme.Hom.comp_appTop x
    (repForget out inn k d f))).trans ?_
  exact congrArg x.appTop (AffineSpace.reindex_appTop_coord _ _ _)

variable [Finite I]

/-- A stable flag stays stable when arrows are forgotten. -/
theorem exists_flagForget (f : Ω' → Ω) :
    ∃ g : flagScheme out inn k d ν ⟶ flagScheme (out ∘ f) (inn ∘ f) k d ν,
      g ≫ flagMap (out ∘ f) (inn ∘ f) k d ν = flagMap out inn k d ν ≫ repForget out inn k d f ∧
        flagPoint g = flagPoint (𝟙 (flagScheme out inn k d ν)) :=
  exists_hom_flagScheme (isStableFlag_iff_mapsTo.2 fun h => by
    rw [pointMatrix_comp_repForget]
    have := isStableFlag_flagPoint (𝟙 (flagScheme out inn k d ν))
    rw [Category.id_comp] at this
    exact isStableFlag_iff_mapsTo.1 this (f h))

variable (out inn k d ν) in
/-- The restriction of representations with a stable flag along a map of sets of arrows. -/
noncomputable def flagForget (f : Ω' → Ω) :
    flagScheme out inn k d ν ⟶ flagScheme (out ∘ f) (inn ∘ f) k d ν :=
  (exists_flagForget f).choose

/-- The representation that belongs to `flagForget`. -/
@[reassoc]
theorem flagForget_flagMap (f : Ω' → Ω) :
    flagForget out inn k d ν f ≫ flagMap (out ∘ f) (inn ∘ f) k d ν =
      flagMap out inn k d ν ≫ repForget out inn k d f :=
  (exists_flagForget f).choose_spec.1

/-- The flag does not change under `flagForget`. -/
theorem flagPoint_comp_flagForget (f : Ω' → Ω) (g : T ⟶ flagScheme out inn k d ν) (i : I) :
    flagPoint (g ≫ flagForget out inn k d ν f) i = flagPoint g i := by
  rw [flagPoint_comp, flagForget, (exists_flagForget f).choose_spec.2, ← flagPoint_comp,
    Category.comp_id]

variable (A : Set Ω)

/-- A representation with a stable flag is determined by its restriction to the arrows outside `A`
and the matrices of the arrows in `A`. -/
theorem hom_flagScheme_ext_of_forget {x y : T ⟶ flagScheme out inn k d ν}
    (h : x ≫ flagForget out inn k d ν (Subtype.val : {a // a ∉ A} → Ω) =
      y ≫ flagForget out inn k d ν Subtype.val)
    (h' : ∀ a ∈ A, pointMatrix (x ≫ flagMap out inn k d ν) a =
      pointMatrix (y ≫ flagMap out inn k d ν) a) : x = y := by
  have e := congrArg (· ≫ flagMap _ _ k d ν) h
  simp only [Category.assoc, flagForget_flagMap] at e
  refine hom_flagScheme_ext (hom_repSpace_ext ?_ fun a => ?_) fun i => ?_
  · have := congrArg (· ≫ (repSpace _ _ k d ↘ Spec (.of k))) e
    simpa only [Category.assoc, repForget_over] using this
  · by_cases ha : a ∈ A
    · exact h' a ha
    · have := congrArg (fun z => pointMatrix z ⟨a, ha⟩) e
      simp only [← Category.assoc] at this
      rwa [pointMatrix_comp_repForget, pointMatrix_comp_repForget] at this
  · rw [← flagPoint_comp_flagForget Subtype.val x, h, flagPoint_comp_flagForget]

variable {A}

/-- In adapted bases the matrices of the arrows in `A` can be any block triangular matrices. -/
theorem exists_hom_flagScheme_of_forget
    (y : T ⟶ flagScheme (out ∘ (Subtype.val : {a // a ∉ A} → Ω)) (inn ∘ Subtype.val) k d ν)
    {G : ∀ i, Matrix (Fin (d i)) (Σ r, Fin (ν r i)) Γ(T, ⊤)}
    {G' : ∀ i, Matrix (Σ r, Fin (ν r i)) (Fin (d i)) Γ(T, ⊤)}
    (hG : ∀ i, (flagPoint y i).IsAdapted (G i) (G' i))
    (Z : ∀ a : A, Matrix (Σ r, Fin (ν r (inn a))) (Σ r, Fin (ν r (out a))) Γ(T, ⊤))
    (hZ : ∀ a p q, level p < level q → Z a p q = 0) :
    ∃ x : T ⟶ flagScheme out inn k d ν, x ≫ flagForget out inn k d ν Subtype.val = y ∧
      ∀ a : A, pointMatrix (x ≫ flagMap out inn k d ν) a = G (inn a) * Z a * G' (out a) := by
  classical
  let M (a : Ω) : Matrix (Fin (d (inn a))) (Fin (d (out a))) Γ(T, ⊤) :=
    if ha : a ∈ A then G (inn a) * Z ⟨a, ha⟩ * G' (out a) else
      pointMatrix (y ≫ flagMap _ _ k d ν) ⟨a, ha⟩
  let x : T ⟶ repSpace out inn k d := AffineSpace.homOfVector
    (y ≫ flagMap _ _ k d ν ≫ (repSpace _ _ k d ↘ Spec (.of k))) fun b => M b.1 b.2.1 b.2.2
  have hx (a : Ω) : pointMatrix x a = M a := by
    ext p q
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  obtain ⟨z, hz, hz'⟩ := exists_hom_flagScheme (x := x) (V := flagPoint y)
    (isStableFlag_iff_mapsTo.2 fun a => by
      rw [hx]
      by_cases ha : a ∈ A
      · rw [(hG _).mapsTo_iff (hG _)]
        intro p q hpq
        simp only [M, dif_pos ha]
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (hG _).inv_mul, Matrix.one_mul,
          Matrix.mul_assoc, (hG _).inv_mul, Matrix.mul_one, hZ _ _ _ hpq]
      · simp only [M, dif_neg ha]
        exact isStableFlag_iff_mapsTo.1 (isStableFlag_flagPoint y) ⟨a, ha⟩)
  refine ⟨z, hom_flagScheme_ext (hom_repSpace_ext ?_ fun a => ?_) fun i => ?_, fun a => ?_⟩
  · simp only [Category.assoc, flagForget_flagMap_assoc, repForget_over]
    rw [← Category.assoc, hz, AffineSpace.homOfVector_over]
  · rw [Category.assoc, flagForget_flagMap, ← Category.assoc, pointMatrix_comp_repForget, hz, hx]
    exact dif_neg a.2
  · rw [flagPoint_comp_flagForget]
    exact congrFun hz' i
  · rw [hz, hx]
    exact dif_pos a.2

variable (out inn ν A) in
/-- The pairs of basis vectors at the end and the start of an arrow in `A`, the first not in an
earlier block. -/
abbrev ArrowIndex : Type u :=
  Σ a : A, {p : (Σ r, Fin (ν r (inn a))) × (Σ r, Fin (ν r (out a))) // level p.2 ≤ level p.1}

/-- The block triangular matrix of an arrow in `A` with given entries. -/
def triangularMatrix {R : Type*} [Zero R] (c : ArrowIndex out inn ν A → R) (a : A) :
    Matrix (Σ r, Fin (ν r (inn a))) (Σ r, Fin (ν r (out a))) R :=
  .of fun p q => if h : level q ≤ level p then c ⟨a, (p, q), h⟩ else 0

omit [Finite I] in
/-- A ring homomorphism maps a block triangular matrix entry by entry. -/
theorem triangularMatrix_comp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (c : ArrowIndex out inn ν A → R) (a : A) :
    triangularMatrix (φ ∘ c) a = (triangularMatrix c a).map φ := by
  ext p q
  simp only [triangularMatrix, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Forgetting the arrows in `A` is, locally on the target, the projection of an affine space. The
coordinates are the entries of the matrices of the arrows in adapted bases. -/
theorem exists_isPullback_flagForget
    (s : flagScheme (out ∘ (Subtype.val : {a // a ∉ A} → Ω)) (inn ∘ Subtype.val) k d ν) :
    ∃ (U : Scheme.Opens _) (_ : s ∈ U) (G : ∀ i, Matrix (Fin (d i)) (Σ r, Fin (ν r i)) Γ(U, ⊤))
      (G' : ∀ i, Matrix (Σ r, Fin (ν r i)) (Fin (d i)) Γ(U, ⊤))
      (x : 𝔸(ArrowIndex out inn ν A; U) ⟶ flagScheme out inn k d ν),
      (∀ i, (flagPoint U.ι i).IsAdapted (G i) (G' i)) ∧
      IsPullback x (𝔸(ArrowIndex out inn ν A; U) ↘ U) (flagForget out inn k d ν Subtype.val) U.ι ∧
      ∀ a : A, pointMatrix (x ≫ flagMap out inn k d ν) a =
        (G (inn a)).map (𝔸(ArrowIndex out inn ν A; U) ↘ U).appTop *
          triangularMatrix (AffineSpace.coord _) a *
            (G' (out a)).map (𝔸(ArrowIndex out inn ν A; U) ↘ U).appTop := by
  obtain ⟨U, hs, G, G', hG⟩ := exists_isAdapted (flagPoint (𝟙 _)) s
  simp only [← flagPoint_comp, Category.comp_id] at hG
  have hG' {T : Scheme.{u}} (t : T ⟶ U) (i : I) : (flagPoint (t ≫ U.ι) i).IsAdapted
      ((G i).map t.appTop) ((G' i).map t.appTop) := by
    rw [flagPoint_comp]
    exact (hG i).pullback t
  obtain ⟨x, hx, hx'⟩ := exists_hom_flagScheme_of_forget
    ((𝔸(ArrowIndex out inn ν A; U) ↘ U) ≫ U.ι) (hG' _)
    (triangularMatrix (AffineSpace.coord (n := ArrowIndex out inn ν A) U.toScheme))
    fun a p q hpq => dif_neg (not_le.2 hpq)
  have key {T : Scheme.{u}} (t : T ⟶ 𝔸(ArrowIndex out inn ν A; U)) (a : A) :
      pointMatrix ((t ≫ x) ≫ flagMap out inn k d ν) a =
        (G (inn a)).map (t ≫ 𝔸(ArrowIndex out inn ν A; U) ↘ U).appTop *
          triangularMatrix (t.appTop ∘ AffineSpace.coord _) a *
            (G' (out a)).map (t ≫ 𝔸(ArrowIndex out inn ν A; U) ↘ U).appTop := by
    have e := congrArg (fun M : Matrix _ _ _ => M.map t.appTop.hom) (hx' a)
    rw [Matrix.map_mul, Matrix.map_mul] at e
    rw [Category.assoc, pointMatrix_comp]
    rw [← triangularMatrix_comp] at e
    rw [Scheme.Hom.comp_appTop]
    exact e
  refine ⟨U, hs, G, G', x, hG, ⟨⟨hx⟩, ⟨PullbackCone.IsLimit.mk hx (fun s =>
    AffineSpace.homOfVector s.snd fun b => ((G' (inn b.1)).map s.snd.appTop *
      pointMatrix (s.fst ≫ flagMap out inn k d ν) b.1 * (G (out b.1)).map s.snd.appTop)
        b.2.1.1 b.2.1.2) (fun s => ?_) (fun s => AffineSpace.homOfVector_over _ _)
          fun s t ht ht' => ?_⟩⟩, hx'⟩
  · refine hom_flagScheme_ext_of_forget A ?_ fun a ha => ?_
    · rw [Category.assoc, hx, ← Category.assoc, AffineSpace.homOfVector_over, s.condition]
    · have hs (i : I) := hG' s.snd i
      rw [← s.condition] at hs
      simp only [flagPoint_comp_flagForget] at hs
      have hM := ((hs _).mapsTo_iff (hs _)).1
        (isStableFlag_iff_mapsTo.1 (isStableFlag_flagPoint s.fst) a)
      rw [key _ ⟨a, ha⟩, AffineSpace.homOfVector_over]
      have hZ : triangularMatrix ((AffineSpace.homOfVector s.snd fun b : ArrowIndex out inn ν A =>
          ((G' (inn b.1)).map s.snd.appTop * pointMatrix (s.fst ≫ flagMap out inn k d ν) b.1 *
            (G (out b.1)).map s.snd.appTop) b.2.1.1 b.2.1.2).appTop ∘ AffineSpace.coord _) ⟨a, ha⟩ =
          (G' (inn a)).map s.snd.appTop * pointMatrix (s.fst ≫ flagMap out inn k d ν) a *
            (G (out a)).map s.snd.appTop := by
        ext p q
        by_cases hpq : level q ≤ level p
        · exact (dif_pos hpq).trans (AffineSpace.homOfVector_appTop_coord _ _ _)
        · exact (dif_neg hpq).trans (hM p q (not_le.1 hpq)).symm
      rw [hZ, Matrix.mul_assoc, Matrix.mul_assoc, (hs _).mul_inv, Matrix.mul_one,
        ← Matrix.mul_assoc, (hs _).mul_inv, Matrix.one_mul]
  · refine AffineSpace.hom_ext (ht'.trans (AffineSpace.homOfVector_over _ _).symm) fun b => ?_
    have hs (i : I) := hG' s.snd i
    rw [AffineSpace.homOfVector_appTop_coord, ← ht, key, ht', ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, (hs _).inv_mul, Matrix.one_mul, Matrix.mul_assoc, (hs _).inv_mul,
      Matrix.mul_one]
    rw [triangularMatrix, Matrix.of_apply, dif_pos b.2.2]
    rfl

end ComparisonTheorems.GeometricCanonicalBasis
