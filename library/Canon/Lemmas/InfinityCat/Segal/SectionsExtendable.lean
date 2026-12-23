import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension

/-!
# Extending marked maps into coCartesian sections

Marked maps extend stably from `A` to `B` in the coCartesian fibration of coCartesian sections
along `P` as soon as marked maps extend stably from `A ⊗ P` to `B ⊗ P` in the given fibration,
every edge of `P` being marked.

## Main results

* `InfinityCat.IsStablyExtendable.coCartesianSections`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S B P Z : SSet.{u}} [Quasicategory S] [Quasicategory Z] {q : X ⟶ S} {g : P ⊗ Z ⟶ S}

/-- Stable extendability over the product with `P` gives stable extendability for the coCartesian
sections along `P`. -/
theorem IsStablyExtendable.coCartesianSections (hq : IsCoCartesianFibration q) {A : B.Subcomplex}
    {w : B ⟶ Z} {G : B ⊗ P ⟶ S} (hG : lift (snd B P) (fst B P ≫ w) ≫ g = G)
    (h : IsStablyExtendable q (A.unionProd (⊥ : P.Subcomplex))
      (markProd Set.univ (Set.univ : Set (P _⦋1⦌))) G) :
    IsStablyExtendable (coCartesianSectionsProj q g) A Set.univ w := by
  intro T T' φ hφ hφM
  have := hq.1
  have hcomp : ∀ (e : (InfinityCat.coCartesianSections q g : SSet.{u}) _⦋1⦌),
      IsCoCartesianEdge (coCartesianSectionsProj q g) e → ∀ k : P _⦋0⦌,
        IsCoCartesianEdge q ((familiesMap q g).app _ (P.σ 0 k, e)) :=
    fun e he => (hq.isCoCartesianEdge_familiesProj_iff e).1 he
  -- the given map, read in `X`
  let U : ((B ⊗ P) ⊗ T).Subcomplex := (A.unionProd (⊥ : P.Subcomplex)).unionProd T'
  let θ : (B ⊗ P) ⊗ T ⟶ B ⊗ T := lift (fst _ _ ≫ fst B P) (snd _ _)
  have hθ : Subcomplex.range (U.ι ≫ θ) ≤ A.unionProd T' := by
    rintro Δ _ ⟨x, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 x.2 with h | h
    · exact Or.inl h
    · exact Or.inr (((Subcomplex.mem_unionProd_iff _ _ _).1 h).resolve_left fun h => h)
  let f : (U : SSet.{u}) ⟶ X :=
    lift (U.ι ≫ fst _ _ ≫ snd B P) (Subcomplex.lift (U.ι ≫ θ) hθ ≫ φ) ≫ familiesMap q g
  obtain ⟨F, hF, hFq, hFM⟩ := h T T' f
    (by
      rw [Category.assoc, familiesMap_comp, lift_whiskerLeft_assoc, Category.assoc, hφ,
        Subcomplex.lift_ι_assoc, ← hG, Category.assoc, comp_lift_assoc, comp_lift_assoc,
        lift_fst_assoc]
      ext Δ x
      rfl)
    (by
      rintro ⟨⟨⟨b, π⟩, t⟩, hx⟩ (⟨⟨-, k, hk⟩ | ⟨-, c, hc⟩, s, hs⟩ | h)
      · obtain rfl : π = P.σ 0 k := hk
        refine hcomp _ (hφM _ (Or.inl ⟨Set.mem_univ _, s, hs⟩)) k
      · obtain rfl : b = B.σ 0 c := hc
        obtain rfl : t = T.σ 0 s := hs
        have hmem : (c, s) ∈ (A.unionProd T').obj (op ⦋0⦌) := by
          have h := (A.unionProd T').map (SimplexCategory.δ (0 : Fin 2)).op (hθ _ ⟨⟨_, hx⟩, rfl⟩)
          have e : (B ⊗ T).δ 0 (B.σ 0 c, T.σ 0 s) = (c, s) :=
            Prod.ext (δ_comp_σ_self_apply (i := 0) c) (δ_comp_σ_self_apply (i := 0) s)
          exact e ▸ h
        change IsCoCartesianEdge q ((familiesMap q g).app _ (π, φ.app _ ⟨(B.σ 0 c, T.σ 0 s), _⟩))
        rw [show φ.app _ ⟨(B.σ 0 c, T.σ 0 s), _⟩ =
          (InfinityCat.coCartesianSections q g : SSet.{u}).σ 0 (φ.app _ ⟨(c, s), hmem⟩) from
            σ_naturality_apply φ 0 (⟨(c, s), hmem⟩ : (A.unionProd T' : SSet.{u}) _⦋0⦌)]
        exact isCoCartesianEdge_familiesMap _ _
      · exact absurd h.1 (Set.notMem_empty _))
  -- read the extension in the sections
  let assoc : P ⊗ (B ⊗ T) ⟶ (B ⊗ P) ⊗ T :=
    lift (lift (snd _ _ ≫ fst B T) (fst _ _)) (snd _ _ ≫ snd B T)
  obtain ⟨F', hF'₁, hF'₂⟩ := exists_hom_coCartesianFamilies (g := g) (assoc ≫ F) (fst B T ≫ w)
    (by
      rw [Category.assoc, hFq, ← hG]
      ext d x
      rfl)
    (by
      rintro π ⟨b, t⟩
      exact hFM ((B.σ 0 b, π), T.σ 0 t) (Or.inl ⟨Or.inr ⟨Set.mem_univ _, b, rfl⟩, t, rfl⟩))
  refine ⟨F', coCartesianFamilies_hom_ext ?_ ?_, hF'₂, ?_⟩
  · rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hF'₁, uncurry_eq_familiesMap]
    ext Δ ⟨π, ⟨⟨b, t⟩, hbt⟩⟩
    have hx : ((b, π), t) ∈ U.obj Δ := by
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hbt with h | h
      · exact Or.inl h
      · exact Or.inr ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ) ⟨((b, π), t), hx⟩
  · rw [Category.assoc, hF'₂]
    exact hφ.symm
  · rintro ⟨e, t⟩ (⟨-, s, hs⟩ | h)
    · obtain rfl : t = T.σ 0 s := hs
      refine hq.isCoCartesianEdge_familiesProj _ fun k => ?_
      rw [uncurry_eq_familiesMap] at hF'₁
      refine (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
        (NatTrans.congr_app hF'₁ (op ⦋1⦌))
          ((P.σ 0 k, (e, T.σ 0 s)) : (P ⊗ (B ⊗ T)) _⦋1⦌))).mpr ?_
      exact hFM ((e, P.σ 0 k), T.σ 0 s) (Or.inl ⟨Or.inl ⟨Set.mem_univ _, k, rfl⟩, s, rfl⟩)
    · exact absurd h.1 (Set.notMem_empty _)

end InfinityCat
