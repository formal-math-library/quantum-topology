import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap
import Canon.Lemmas.HigherCat.HoPullbackEnds
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Complete
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Fibre

/-!
# The arrows between two families of objects of an (n+1)-category

## Main results

* `FurtherProofs.RelativeLoops.isTruncatedMap_id_of_isFibreOver`: an n-uple simplicial space
  over a set is truncated as soon as its parts over the elements of the set are.
* `FurtherProofs.RelativeLoops.isNCategory_arrowsOver`: the arrows between two families of
  objects of an (n+1)-category form an n-category, if the source of the families is homotopically
  discrete.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace HigherFusion.Condensation

variable {n : ℕ} {D : Type u}

/-- A coproduct of homotopically discrete simplicial sets is homotopically discrete. -/
theorem isHomotopicallyDiscrete_sigmaSSet {A : D → SSet.{u}}
    (hA : ∀ d, IsHomotopicallyDiscrete (A d)) : IsHomotopicallyDiscrete (sigmaSSet A) := by
  let e : sigmaSSet (fun d => discrete.obj (SSet.π₀ (A d))) ≅ discrete.obj (Σ d, SSet.π₀ (A d)) :=
    NatIso.ofComponents fun _ => Iso.refl _
  exact (isWeakEquivalence_toComponents_iff_exists _).2
    ⟨_, sigmaMap _ ≫ e.hom, (isWeakEquivalence_sigmaMap _ hA).comp (isWeakEquivalence_of_isIso _)⟩

/-- There are no arrows between objects over different elements of a set. -/
theorem isEmpty_homSpace_of_ne {B : NUpleSimplicialSpace.{u} (n + 1)}
    (q : B ⟶ (Functor.const _).obj (discrete.obj D)) {x y : B.Obj}
    (h : (q.app _).app (op ⦋0⦌) x ≠ (q.app _).app (op ⦋0⦌) y) :
    IsEmpty (B.homSpace x y).Obj := by
  refine ⟨fun v => h ?_⟩
  have hv := π₀_mk_app_fst_eq _ _ v
  have hq {M M' : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (f : M ⟶ M') (z : (B.obj M) _⦋0⦌) :
      (q.app M').app (op ⦋0⦌) ((B.map f).app (op ⦋0⦌) z) = (q.app M).app (op ⦋0⦌) z :=
    congrArg (fun t => t.app (op ⦋0⦌) z) (q.naturality f)
  let t := (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op
  let a (i : Fin 2) := ((consFunctor n).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ i, 𝟙 (zeroIndex n)) :
    ((⦋0⦌, zeroIndex n) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, zeroIndex n))).op
  let z : (B.obj (op ((consFunctor n).obj (⦋1⦌, zeroIndex n)))) _⦋0⦌ :=
    (hoPullback.fst _ _).app (op ⦋0⦌) v
  have key (j) := (discreteHomEquiv_mk _ _).symm.trans ((congrArg (discreteHomEquiv
    (j ≫ q.app (op ((consFunctor n).obj (⦋0⦌, zeroIndex n))))) hv).trans (discreteHomEquiv_mk _ _))
  have h₀ : (q.app _).app (op ⦋0⦌) ((B.map (a 0)).app (op ⦋0⦌) z) =
      (q.app _).app (op ⦋0⦌) ((B.map t).app (op ⦋0⦌) x) :=
    (key (fst (B.obj _) (B.obj _))).trans (congrArg ((q.app _).app (op ⦋0⦌))
      (const_app_vertex _ ((hoPullback.snd _ _).app (op ⦋0⦌) v)))
  have h₁ : (q.app _).app (op ⦋0⦌) ((B.map (a 1)).app (op ⦋0⦌) z) =
      (q.app _).app (op ⦋0⦌) ((B.map t).app (op ⦋0⦌) y) :=
    (key (snd (B.obj _) (B.obj _))).trans (congrArg ((q.app _).app (op ⦋0⦌))
      (const_app_vertex _ ((hoPullback.snd _ _).app (op ⦋0⦌) v)))
  rw [hq, hq] at h₀ h₁
  exact h₀.symm.trans h₁

/-- The identity of an n-uple simplicial space without objects is truncated. -/
theorem isTruncatedMap_id_of_isEmpty (B : NUpleSimplicialSpace.{u} n) [IsEmpty B.Obj] :
    IsTruncatedMap (𝟙 B) := by
  cases n with
  | zero =>
    intro T f g _
    have e : f = g := by
      ext L z
      exact isEmptyElim (α := B.Obj)
        (f.app (op ⦋0⦌) (T.map (SimplexCategory.const ⦋0⦌ L.unop 0).op z))
    rw [e]
  | succ n => exact fun x => isEmptyElim x

/-- An n-uple simplicial space over a set is truncated as soon as its parts over the elements of
the set are. -/
theorem isTruncatedMap_id_of_isFibreOver {B : NUpleSimplicialSpace.{u} n}
    {q : B ⟶ (Functor.const _).obj (discrete.obj D)} {F : D → NUpleSimplicialSpace.{u} n}
    {φ : ∀ d, F d ⟶ B} (h : ∀ d, IsFibreOver q d (φ d)) (kB : ∀ M, SSet.KanComplex (B.obj M))
    (kF : ∀ d M, SSet.KanComplex ((F d).obj M)) (hF : ∀ d, IsTruncatedMap (𝟙 (F d))) :
    IsTruncatedMap (𝟙 B) := by
  cases n with
  | zero =>
    have := kB (op (zeroIndex 0))
    refine (isTruncatedMap_id_iff_isHomotopicallyDiscrete B).2 ?_
    have hd (d) : IsHomotopicallyDiscrete ((F d).obj (op (zeroIndex 0))) := by
      have := kF d (op (zeroIndex 0))
      exact (isTruncatedMap_id_iff_isHomotopicallyDiscrete (F d)).1 (hF d)
    let ψ := sigmaDesc fun d => (φ d).app (op (zeroIndex 0))
    have : IsIso ψ := by
      have hψ (L) : IsIso (ψ.app L) := by
        refine (isIso_iff_bijective _).2 ⟨?_, fun z => ?_⟩
        · rintro ⟨d, z⟩ ⟨d', z'⟩ hz
          obtain rfl : d = d' := (((h d).mem_range_iff _ L _).1 ⟨z, rfl⟩).symm.trans
            (((h d').mem_range_iff _ L _).1 ⟨z', hz.symm⟩)
          exact congrArg (Sigma.mk d) ((h d).injective _ L hz)
        · obtain ⟨a, ha⟩ := ((h ((q.app _).app L z)).mem_range_iff _ L z).2 rfl
          exact ⟨⟨_, a⟩, ha⟩
      exact NatIso.isIso_of_isIso_app ψ
    exact (isWeakEquivalence_toComponents_iff_of_isWeakEquivalence (isWeakEquivalence_of_isIso ψ)).1
      (isHomotopicallyDiscrete_sigmaSSet hd)
  | succ n =>
    intro x y
    rw [homSpaceMap_id]
    by_cases hxy : (q.app _).app (op ⦋0⦌) x = (q.app _).app (op ⦋0⦌) y
    · obtain ⟨d, hd⟩ : ∃ d, (q.app _).app (op ⦋0⦌) x = d := ⟨_, rfl⟩
      obtain ⟨a, rfl⟩ := ((h d).mem_range_iff _ _ x).2 hd
      obtain ⟨b, rfl⟩ := ((h d).mem_range_iff _ _ y).2 (hxy.symm.trans hd)
      have := (NatTrans.isIso_iff_isIso_app _).1 ((h d).isIso_homSpaceMap a b)
      have hab := hF d a b
      rw [homSpaceMap_id] at hab
      exact isTruncatedMap_id_map_of_levelwise (homSpaceMap (φ d) a b)
        (kanComplex_homSpace_obj (kF d) a b) (kanComplex_homSpace_obj kB _ _)
        (fun K => @isWeakEquivalence_of_isIso _ _ _ (this K)) hab
    · have := isEmpty_homSpace_of_ne q hxy
      exact isTruncatedMap_id_of_isEmpty _

/-- The arrows between two families of objects of an (n+1)-category form an n-category, if the
source of the families is homotopically discrete. -/
theorem isNCategory_arrowsOver {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNCategory X)
    {S : SSet.{u}} [SSet.KanComplex S] (hS : IsHomotopicallyDiscrete S)
    (σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))) : IsNCategory (arrowsOver σ τ) := by
  obtain ⟨r, hr⟩ := (SSet.π₀.mk_surjective (X := S)).hasRightInverse
  obtain ⟨ε, hε, -⟩ := exists_isWeakEquivalence_discrete hS hr
  have := discrete_kanComplex (SSet.π₀ S)
  have kX M := hX.1.2.1 (unop M)
  refine (isTruncatedMap_id_iff_isNCategory (isCompleteNFoldSegal_arrowsOver hX.1 σ τ)).1
    (isTruncatedMap_id_map_of_levelwise (arrowsOverMap (σ := ε ≫ σ) (τ := ε ≫ τ) (𝟙 X) ε
      (Category.comp_id _) (Category.comp_id _)) (kanComplex_arrowsOver_obj kX _ _)
      (kanComplex_arrowsOver_obj kX _ _) (isWeakEquivalence_arrowsOverMap_id_app kX hε _ _)
      (isTruncatedMap_id_of_isFibreOver (fun d => isFibreOver_fibreHom _ _ d rfl rfl)
        (kanComplex_arrowsOver_obj kX _ _) (fun d => kanComplex_homSpace_obj kX _ _) fun d => ?_))
  exact (isTruncatedMap_id_iff_isNCategory (isCompleteNFoldSegal_homSpace hX.1 _ _)).2 (hX.2 _ _)

end FurtherProofs.RelativeLoops
