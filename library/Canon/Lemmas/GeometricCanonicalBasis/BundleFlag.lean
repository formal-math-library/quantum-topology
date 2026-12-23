import Canon.Lemmas.GeometricCanonicalBasis.BlockUnipotent
import Canon.FurtherNotions.GeometricCanonicalBasis.StableFlag

/-!
# The parts of a family of flags

A family of flags of graded modules over a scheme consists of a family of flags in every degree. So
the families of pairs of a representation and a stable flag are the pairs of a family of
representations and of families of flags, one in every degree, that it stabilises.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A flag of type `μ` in the trivial vector bundle of rank `n` on the scheme `T`: the part in one
degree of a family of flags of graded modules. -/
@[ext]
structure BundleFlag {m : ℕ} (n : ℕ) (μ : Fin m → ℕ) (T : Scheme.{u}) where
  /-- The stalk of the step `r` at the point `t`. -/
  sub (t : T) (r : Fin (m + 1)) : Submodule (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t)
  exists_basis (t : T) : ∃ U : T.Opens, t ∈ U ∧
    ∃ b : Module.Basis (Σ r : Fin m, Fin (μ r)) Γ(T, U) (Fin n → Γ(T, U)),
      ∀ (s : T) (hs : s ∈ U) (r : Fin (m + 1)), sub s r =
        Submodule.span _ ((fun j => T.presheaf.germ U s hs ∘ b j) '' {j | r.1 ≤ j.1.1})

/-- The number of the block to which a member of an adapted basis belongs. -/
def level {m : ℕ} {μ : Fin m → ℕ} (j : Σ r : Fin m, Fin (μ r)) : ℕ := j.1.1

namespace BundleFlag

variable {m n : ℕ} {μ : Fin m → ℕ} {T T' T'' : Scheme.{u}}

/-- The stalk of a flag has an adapted basis. -/
theorem exists_basis_stalk (V : BundleFlag n μ T) (t : T) :
    ∃ b : Module.Basis (Σ r : Fin m, Fin (μ r)) (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t),
      ∀ r : Fin (m + 1), V.sub t r = flagStep level b r := by
  obtain ⟨U, hU, b, hb⟩ := V.exists_basis t
  obtain ⟨b', hb'⟩ := exists_basis_comp (T.presheaf.germ U t hU).hom b
  exact ⟨b', fun r => (hb t hU r).trans (congrArg _ (Set.image_congr fun j _ => (hb' j).symm))⟩

/-- The pull-back of a flag along a morphism of schemes. -/
noncomputable def pullback (f : T' ⟶ T) (V : BundleFlag n μ T) : BundleFlag n μ T' where
  sub t r := Submodule.span _ ((f.stalkMap t ∘ ·) '' (V.sub (f t) r : Set _))
  exists_basis t := by
    obtain ⟨U, hU, b, hb⟩ := V.exists_basis (f t)
    obtain ⟨b', hb'⟩ := exists_basis_comp (f.app U).hom b
    refine ⟨f ⁻¹ᵁ U, hU, b', fun s hs r => ?_⟩
    rw [hb (f s) hs r]
    refine (span_comp_image_span (f.stalkMap s).hom _).trans ?_
    rw [Set.image_image]
    congr 2
    ext j a
    simp only [hb', Function.comp_apply]
    exact Scheme.Hom.germ_stalkMap_apply f U s hs (b j a)

/-- The pull-back of a flag along the identity is the flag itself. -/
@[simp] theorem pullback_id (V : BundleFlag n μ T) : V.pullback (𝟙 T) = V := by
  ext t r : 3
  simp only [pullback, Scheme.Hom.stalkMap_id]
  exact (congrArg _ (Set.image_id _)).trans (Submodule.span_eq _)

/-- The pull-back of a flag along a composition is the pull-back in two steps. -/
theorem pullback_comp (g : T'' ⟶ T') (f : T' ⟶ T) (V : BundleFlag n μ T) :
    V.pullback (g ≫ f) = (V.pullback f).pullback g := by
  ext t r : 3
  simp only [pullback, Scheme.Hom.stalkMap_comp]
  refine Eq.trans ?_ (span_comp_image_span (g.stalkMap t).hom _).symm
  rw [Set.image_image]
  rfl

end BundleFlag

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {T T' : Scheme.{u}}

/-- The family of representations `x` maps every step of the family `V` of flags into itself. -/
def IsStableFlag (x : T ⟶ repSpace out inn k d)
    (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T) : Prop :=
  ∀ (t : T) (r : Fin (m + 1)) (h : Ω), ∀ v ∈ (V (out h)).sub t r,
    ((pointMatrix x h).map (T.presheaf.germ ⊤ t trivial)).mulVec v ∈ (V (inn h)).sub t r

/-- If a step of a flag is spanned by some vectors, then after a change of rings it is spanned by
their images. -/
theorem PartialFlag.sub_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (V : PartialFlag R d ν) {r : Fin (m + 1)} {i : I} {s : Set (Fin (d i) → R)}
    (h : V.sub r i = .span R s) : (V.map φ).sub r i = .span S ((φ ∘ ·) '' s) := by
  rw [← span_comp_image_span, ← h]
  rfl

/-- A family of flags of graded modules is a family of flags in every degree. -/
def StableFlag.part (V : StableFlag out inn k d ν T) (i : I) :
    BundleFlag (d i) (fun r => ν r i) T where
  sub t r := (V.flag t).sub r i
  exists_basis t := by
    obtain ⟨U, hU, W, hW⟩ := V.exists_map_eq t
    obtain ⟨b, hb⟩ := W.exists_basis i
    refine ⟨U, hU, b, fun s hs r => ?_⟩
    rw [← hW s hs, W.sub_map _ (hb r), Set.image_image]

/-- Flags of graded modules at the points of a scheme come from flags over the rings of functions
if this holds in every degree. -/
theorem exists_partialFlag_map_eq [Finite I] (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T)
    {F : ∀ t : T, PartialFlag (T.presheaf.stalk t) d ν}
    (hF : ∀ t r i, (F t).sub r i = (V i).sub t r) (t : T) :
    ∃ (U : T.Opens) (_ : t ∈ U) (W : PartialFlag Γ(T, U) d ν),
      ∀ (s : T) (hs : s ∈ U), W.map (T.presheaf.germ U s hs).hom = F s := by
  choose U hU b hb using fun i => (V i).exists_basis t
  choose b' hb' using fun i =>
    exists_basis_comp (T.presheaf.map (homOfLE (iInf_le U i)).op).hom (b i)
  refine ⟨⨅ i, U i, ?_, .ofBasis (fun r i => .span _ (b' i '' {j | r.1 ≤ j.1.1}))
    fun i => ⟨b' i, fun _ => rfl⟩, fun s hs => PartialFlag.ext (funext₂ fun r i => ?_)⟩
  · rw [← SetLike.mem_coe, Opens.coe_iInf]
    exact Set.mem_iInter.2 hU
  · rw [hF, hb i s (iInf_le U i hs), PartialFlag.sub_map _ _ rfl, Set.image_image]
    congr 2
    ext j a
    simp only [hb', Function.comp_apply]
    exact TopCat.Presheaf.germ_res_apply T.presheaf _ s hs (b i j a)

/-- The inverse image of a family of representations stabilises the inverse images of the flags that
the family stabilises. -/
theorem IsStableFlag.pullback {x : T ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T} (hV : IsStableFlag x V) (f : T' ⟶ T) :
    IsStableFlag (f ≫ x) fun i => (V i).pullback f := by
  intro t r h v hv
  rw [← map_pointMatrix_stalkMap]
  exact mulVec_mem_span_comp_image (f.stalkMap t).hom (hV (f t) r h) hv

variable (out inn k d ν)

/-- The functor of the pairs of a family of representations on the graded vector space with parts
`k ^ d i` and a family of flags, one in every degree, that it stabilises. -/
noncomputable def flagFamilyFunctor : Scheme.{u}ᵒᵖ ⥤ Type u where
  obj T := {p : (T.unop ⟶ repSpace out inn k d) ×
    ∀ i, BundleFlag (d i) (fun r => ν r i) T.unop // IsStableFlag p.1 p.2}
  map f := ↾fun p => ⟨(f.unop ≫ p.1.1, fun i => (p.1.2 i).pullback f.unop), p.2.pullback f.unop⟩
  map_id T := ConcreteCategory.hom_ext _ _ fun p => by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact Category.id_comp p.1.1
    · exact funext fun i => (p.1.2 i).pullback_id
  map_comp f g := ConcreteCategory.hom_ext _ _ fun p => Subtype.ext (Prod.ext
    (Category.assoc g.unop f.unop p.1.1)
    (funext fun i => (p.1.2 i).pullback_comp g.unop f.unop))

/-- The two functors of pairs agree. -/
noncomputable def stableFlagFunctorIso [Finite I] :
    stableFlagFunctor out inn k d ν ≅ flagFamilyFunctor out inn k d ν :=
  NatIso.ofComponents (fun T => Equiv.toIso
    { toFun V := ⟨(V.rep, V.part), V.stable⟩
      invFun p :=
        { rep := p.1.1
          flag t := .ofBasis (fun r i => (p.1.2 i).sub t r) fun i => (p.1.2 i).exists_basis_stalk t
          exists_map_eq := exists_partialFlag_map_eq p.1.2 fun _ _ _ => rfl
          stable := p.2 } }) fun _ => rfl

end ComparisonTheorems.GeometricCanonicalBasis
