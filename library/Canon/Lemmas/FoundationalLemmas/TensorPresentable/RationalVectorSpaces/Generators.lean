import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Colimits
import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Lemmas.InfinityCat.CompactObjects.FiniteFactor
import Canon.Lemmas.InfinityCat.NerveLift
import Canon.Lemmas.InfinityCat.TruthValuesPresentable
import Canon.Lemmas.SSet.HomSpaceNerveCatSmall
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Generators of the category of rational vector spaces

A space with a countable basis is `ℵ₁`-compact in the nerve of the category of vector spaces over
`ℚ`, and every space is the colimit of the `ℵ₁`-filtered diagram of the spans of the countable
parts of one of its bases.  The mapping spaces of the nerve are small.

## Main results

* `RatVect.isCardinalCompact_free`: spaces with countable bases are compact.
* `RatVect.exists_generators`: a small set of compact spaces generates.
* `RatVect.exists_small_isWeakEquivalence_homSpace`: the mapping spaces are small.
-/

open CategoryTheory Simplicial SSet InfinityCat Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped Cardinal

noncomputable section

namespace FoundationalLemmas.TensorPresentable.RatVect

/-- In a filtered simplicial set for an uncountable cardinal a diagram with countably many
nondegenerate simplices is homotopic to a constant one. -/
theorem exists_nullhomotopy {κ : Cardinal.{0}} (hκ : ℵ₀ < κ) {K : SSet.{1}}
    (hK : SSet.IsCardinalFiltered.{0} κ K) (S : SSet.{1}) [Countable S.N] (s : S ⟶ K) :
    ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v := by
  have hg : Function.Surjective fun t : S.N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ n : ℕ, S.nonDegenerate n) :=
    fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  have := hg.countable
  obtain ⟨c⟩ := hK.2 S s (lt_of_le_of_lt (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0)
    (Cardinal.aleph0_lt_lift.2 hκ))
  exact ⟨coconeApex c, coconeCylinder c, ι₀_coconeCylinder c, ι₁_coconeCylinder c⟩

/-- The space with basis a given type. -/
abbrev free (A : Type) : Vect :=
  ModuleCat.of ℚ (A →₀ ℚ)

section Compact

variable {K : SSet.{1}} (p : K ⟶ nerve Vect)
  (hK : ∀ (S : SSet.{1}) [Countable S.N] (s : S ⟶ K),
    ∃ (v : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
  {a : Vect} (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ a)
  (hu : ∀ (b : Vect) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app (op ⦋0⦌) k) ⟶ b),
    (∀ {k l : K _⦋0⦌} (e : Edge k l), nerve.homEquiv (e.map p) ≫ β l = β k) →
      ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k)

include hK hu in
/-- A map from a space with a countable basis to the colimit factors through a value. -/
theorem exists_factor {A : Type} [Countable A]
    (hα : ∀ {k l : K _⦋0⦌} (e : Edge k l), nerve.homEquiv (e.map p) ≫ α l = α k)
    (f : free A ⟶ a) :
    ∃ (k : K _⦋0⦌) (g : free A ⟶ nerveEquiv (p.app (op ⦋0⦌) k)), g ≫ α k = f := by
  classical
  have hmem : ∀ z : A, f.hom (Finsupp.single z 1) ∈ ⨆ k, LinearMap.range (α k).hom := fun z => by
    rw [iSup_range_eq_top p α hu]
    exact Submodule.mem_top
  choose c hc hsum using fun z => (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (hmem z)
  choose y hy using hc
  let ι := Σ z : A, {k // k ∈ (c z).support}
  let R : K.Subcomplex := ⨆ t : ι, Subcomplex.range (const t.2.1 : Δ[0] ⟶ K)
  have : Countable (R : SSet.{1}).N := countable_N_iSup _
  obtain ⟨v, H, h₀, h₁⟩ := hK R R.ι
  have hR : ∀ t : ι, t.2.1 ∈ R.obj (op ⦋0⦌) := fun t =>
    le_iSup (fun t : ι => Subcomplex.range (const t.2.1 : Δ[0] ⟶ K)) t _
      ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
  let g (z : A) : at₀ p v := ∑ k ∈ (c z).support.attach,
    along p (CommaNerveCat.toVertex H h₀ h₁ ⟨k.1, hR ⟨z, k⟩⟩) (y z k.1)
  refine ⟨v, ModuleCat.ofHom (Finsupp.linearCombination ℚ g),
    ModuleCat.hom_ext (Finsupp.basisSingleOne.ext fun z => ?_)⟩
  change (α v).hom (Finsupp.linearCombination ℚ g (Finsupp.basisSingleOne z)) = _
  rw [Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul, map_sum, ← hsum z,
    Finsupp.sum, ← Finset.sum_attach (c z).support (fun k => c z k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (ConcreteCategory.congr_hom (hα (CommaNerveCat.toVertex H h₀ h₁ ⟨k.1, hR ⟨z, k⟩⟩))
    (y z k.1)).trans (hy z k.1)

include hK hu in
/-- Two maps from a space with a countable basis to a value with one composite to the colimit
become equal along an edge. -/
theorem exists_edge_eq [Small.{0} (K _⦋0⦌)] {A : Type} [Countable A] (k : K _⦋0⦌)
    (g g' : free A ⟶ nerveEquiv (p.app (op ⦋0⦌) k)) (h : g ≫ α k = g' ≫ α k) :
    ∃ (l : K _⦋0⦌) (e : Edge k l),
      g ≫ nerve.homEquiv (e.map p) = g' ≫ nerve.homEquiv (e.map p) := by
  classical
  let d (z : A) : at₀ p k := g.hom (Finsupp.single z 1) - g'.hom (Finsupp.single z 1)
  have hd : ∀ z, (α k).hom (d z) = 0 := fun z =>
    (map_sub (α k).hom _ _).trans
      (sub_eq_zero.2 (ConcreteCategory.congr_hom h (Finsupp.single z 1)))
  choose l e he using fun z => exists_push_eq_zero p α hu (fun S _ s => hK S s) (hd z)
  let B : Option A → K.Subcomplex := fun o => o.elim
    (Subcomplex.range (const k : Δ[0] ⟶ K))
    fun z => Subcomplex.range (yonedaEquiv.symm (e z).edge)
  have : ∀ o, SSet.Finite (B o : SSet.{1}) := by
    rintro (_ | z) <;> dsimp only [B, Option.elim] <;> infer_instance
  let R : K.Subcomplex := ⨆ o, B o
  have : Countable (R : SSet.{1}).N := countable_N_iSup B
  obtain ⟨v, H, h₀, h₁⟩ := hK R R.ι
  have hk : k ∈ R.obj (op ⦋0⦌) :=
    le_iSup B none _ ⟨stdSimplex.obj₀Equiv.symm 0, InitialVertex.const_app_zero _ _⟩
  refine ⟨v, CommaNerveCat.toVertex H h₀ h₁ ⟨k, hk⟩,
    ModuleCat.hom_ext (Finsupp.basisSingleOne.ext fun z => ?_)⟩
  have hz : (e z).edge ∈ R.obj (op ⦋1⦌) :=
    le_iSup B (some z) _ ⟨stdSimplex.objEquiv.symm (𝟙 _), yonedaEquiv_symm_app_id _⟩
  have hl : l z ∈ R.obj (op ⦋0⦌) :=
    (e z).tgt_eq ▸ R.map (SimplexCategory.δ (0 : Fin 2)).op hz
  have h₂ : along p (CommaNerveCat.toVertex H h₀ h₁ ⟨k, hk⟩) (d z) =
      along p (CommaNerveCat.toVertex H h₀ h₁ ⟨l z, hl⟩) (along p (e z) (d z)) :=
    (ConcreteCategory.congr_hom (CommaNerveCat.comp_toVertex.{0, 1} p H h₀ h₁
      (r := ⟨k, hk⟩) (r' := ⟨l z, hl⟩)
      (Edge.mk ⟨_, hz⟩ (Subtype.ext (e z).src_eq) (Subtype.ext (e z).tgt_eq))) _).symm
  rw [he z] at h₂
  simp only [Finsupp.coe_basisSingleOne]
  exact sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h₂.trans (map_zero _)))

end Compact

/-- A space with a countable basis is `ℵ₁`-compact. -/
theorem isCardinalCompact_free (A : Type) [Countable A] :
    SSet.IsCardinalCompact.{0} ℵ₁ (X := nerve Vect) (nerveEquiv.symm (free A)) := by
  intro K hsmall p c hfil hc
  have : Small.{0} (K _⦋0⦌) := hsmall _
  obtain ⟨a, α, ha, hα, hcomp⟩ := InfinityCat.exists_legs_of_cocone.{0, 1} (coconeCylinder c)
    (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
  have hnull := exists_nullhomotopy Cardinal.aleph0_lt_aleph_one hfil
  have hc' := (isColimitCocone_nerve_iff_infinityCat.{0, 1} c).1 hc
  rw [ha] at hc'
  have hu := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, 1} (coconeCylinder c)
    (ι₀_coconeCylinder c) ((ι₁_coconeCylinder c).trans (congrArg const ha)) hα).1 hc'
  refine CommaNerveCat.isWeakEquivalence_fst.{0, 1} (free A) (coconeHomotopy c) ?_
    (fun S _ s => hnull S s) p ?_ α (fun k => ?_) (exists_factor p hnull α hu hcomp)
    (exists_edge_eq p hnull α hu)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans ((ι₁_coconeCylinder c).trans (congrArg const ha))
  · rw [coconeHomotopy_eq_braiding_coconeCylinder, ← Category.assoc]
    exact (congrArg (· ≫ coconeCylinder c) (CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (by simp))).trans (ι₀_coconeCylinder c)
  · rw [coconeHomotopy_eq_braiding_coconeCylinder]
    exact hα k

section CountableParts

variable {I : Type} {M : Vect} (b : Module.Basis I ℚ M)

/-- The countable parts of the index type of a basis. -/
abbrev Part (I : Type) : Type 1 :=
  ULift.{1} {s : Set I // s.Countable}

/-- An injection of a countable part into the natural numbers. -/
def code (F : Part I) : F.down.1 ↪ ℕ :=
  haveI : Countable F.down.1 := F.down.2.to_subtype
  (nonempty_embedding_nat F.down.1).some

/-- A countable part as a set of natural numbers. -/
def numbering (F : Part I) : (Set.range (code F) : Set ℕ) ≃ F.down.1 :=
  (Equiv.ofInjective _ (code F).injective).symm

/-- The inclusion of parts, on numberings. -/
def numberingMap {F G : Part I} (h : F.down.1 ⊆ G.down.1) (y : Set.range (code F)) :
    Set.range (code G) :=
  (numbering G).symm ⟨(numbering F y).1, h (numbering F y).2⟩

/-- The inclusion on numberings keeps the element. -/
theorem numbering_numberingMap {F G : Part I} (h : F.down.1 ⊆ G.down.1)
    (y : Set.range (code F)) :
    (numbering G (numberingMap h y)).1 = (numbering F y).1 :=
  congrArg Subtype.val ((numbering G).apply_symm_apply _)

/-- The inclusion of spans of parts. -/
def inclusion {F G : Part I} (h : F.down.1 ⊆ G.down.1) :
    free (Set.range (code F)) ⟶ free (Set.range (code G)) :=
  ModuleCat.ofHom (Finsupp.lmapDomain ℚ ℚ (numberingMap h))

/-- The inclusions of spans compose. -/
theorem inclusion_comp {F G H : Part I} (h : F.down.1 ⊆ G.down.1) (h' : G.down.1 ⊆ H.down.1)
    (h'' : F.down.1 ⊆ H.down.1) : inclusion h ≫ inclusion h' = inclusion h'' := by
  refine ModuleCat.hom_ext ((Finsupp.lmapDomain_comp ℚ ℚ _ _).symm.trans
    (congrArg (Finsupp.lmapDomain ℚ ℚ) (funext fun y => (numbering H).injective (Subtype.ext ?_))))
  exact ((numbering_numberingMap h' _).trans (numbering_numberingMap h y)).trans
    (numbering_numberingMap h'' y).symm

/-- The inclusion of a part in itself is the identity. -/
theorem inclusion_self {F : Part I} (h : F.down.1 ⊆ F.down.1) : inclusion h = 𝟙 _ :=
  ModuleCat.hom_ext ((congrArg (Finsupp.lmapDomain ℚ ℚ)
    (funext fun y => (numbering F).symm_apply_apply y)).trans (Finsupp.lmapDomain_id _ _))

/-- An edge between parts is an inclusion. -/
theorem subset_of_edge {k l : (nerve (Part I)) _⦋0⦌} (e : Edge k l) :
    (nerveEquiv k).down.1 ⊆ (nerveEquiv l).down.1 :=
  leOfHom (x := nerveEquiv k) (y := nerveEquiv l) (nerve.homEquiv e)

/-- The diagram of the spans of the countable parts. -/
def parts (I : Type) : nerve (Part I) ⟶ nerve Vect :=
  InfinityCat.nerveLift (A := nerve (Part I)) (E := Vect)
    (fun k => free (Set.range (code (nerveEquiv k))))
    (fun e => inclusion (subset_of_edge e))
    (fun _ => inclusion_self _) (fun _ => inclusion_comp _ _ _)

/-- The diagram sends an edge to an inclusion. -/
theorem homEquiv_map_parts {k l : (nerve (Part I)) _⦋0⦌} (e : Edge k l) :
    nerve.homEquiv (e.map (parts I)) = inclusion (subset_of_edge e) :=
  InfinityCat.mk₁_injective ((InfinityCat.mk₁_homEquiv_map _ e).trans
    (InfinityCat.nerveLift_app_edge (A := nerve (Part I)) (E := Vect)
      (fun k => free (Set.range (code (nerveEquiv k))))
      (fun e => inclusion (subset_of_edge e)) _ (fun _ => inclusion_comp _ _ _) e))

include b in
/-- A space with a basis is the colimit of the spans of the countable parts of the basis. -/
theorem exists_isColimitCocone_parts :
    ∃ c : (coconeSpace (parts I)) _⦋0⦌,
      SSet.IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm M := by
  let α : ∀ k, nerveEquiv ((parts I).app (op ⦋0⦌) k) ⟶ M := fun k =>
    ModuleCat.ofHom (Finsupp.linearCombination ℚ fun y => b (numbering (nerveEquiv k) y).1)
  have hα1 : ∀ k y, (α k).hom (Finsupp.single y 1) = b (numbering (nerveEquiv k) y).1 :=
    fun k y => (Finsupp.linearCombination_single ℚ _ _).trans (one_smul _ _)
  have hmap : ∀ {F G : Part I} (h : F.down.1 ⊆ G.down.1) (y : Set.range (code F)),
      (inclusion h).hom (Finsupp.single y 1) = Finsupp.single (numberingMap h y) 1 :=
    fun h y => Finsupp.mapDomain_single
  have hα : ∀ {k l : (nerve (Part I)) _⦋0⦌} (e : Edge k l),
      nerve.homEquiv (e.map (parts I)) ≫ α l = α k := fun {k l} e => by
    rw [homEquiv_map_parts e]
    refine ModuleCat.hom_ext (Finsupp.basisSingleOne.ext fun y => ?_)
    simp only [Finsupp.coe_basisSingleOne]
    exact ((congrArg (α l).hom (hmap _ y)).trans (hα1 l _)).trans
      ((congrArg b (numbering_numberingMap _ y)).trans (hα1 k y).symm)
  obtain ⟨H, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs.{0, 1} (parts I) M α hα
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq H (nerveEquiv.symm M) h₀ h₁
  refine ⟨c, ?_, hx⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{0, 1}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, 1} H h₀ h₁ hl]
  intro W β hβ
  let single : I → (nerve (Part I)) _⦋0⦌ := fun i =>
    nerveEquiv.symm (ULift.up ⟨{i}, Set.countable_singleton i⟩)
  have hsingle : ∀ i, (nerveEquiv (single i)).down.1 = {i} := fun i =>
    congrArg (fun F : Part I => F.down.1) (Equiv.apply_symm_apply nerveEquiv _)
  let el : ∀ i, Set.range (code (nerveEquiv (single i))) := fun i =>
    (numbering _).symm ⟨i, (hsingle i).symm ▸ Set.mem_singleton i⟩
  have hel : ∀ i, (numbering _ (el i)).1 = i := fun i =>
    congrArg Subtype.val ((numbering _).apply_symm_apply _)
  refine ⟨ModuleCat.ofHom (b.constr ℚ fun i => (β (single i)).hom (Finsupp.single (el i) 1)),
    fun k => ModuleCat.hom_ext (Finsupp.basisSingleOne.ext fun y => ?_),
    fun g hg => ModuleCat.hom_ext (b.ext fun i => ?_)⟩
  · simp only [Finsupp.coe_basisSingleOne]
    refine ((congrArg (b.constr ℚ fun i => (β (single i)).hom (Finsupp.single (el i) 1))
      (hα1 k y)).trans (b.constr_basis ℚ _ _)).trans ?_
    have hsub : (nerveEquiv (single (numbering (nerveEquiv k) y).1)).down.1 ⊆
        (nerveEquiv k).down.1 :=
      (hsingle _).symm ▸ Set.singleton_subset_iff.2 (numbering (nerveEquiv k) y).2
    let e : Edge (single (numbering (nerveEquiv k) y).1) k :=
      nerve.homEquiv.symm (homOfLE hsub)
    have h0 := hβ e
    rw [homEquiv_map_parts e] at h0
    refine (ConcreteCategory.congr_hom h0 _).symm.trans (congrArg (β k).hom ((hmap _ _).trans ?_))
    exact congrArg (Finsupp.single · 1) ((numbering _).injective
      (Subtype.ext ((numbering_numberingMap _ _).trans (hel _))))
  · refine Eq.trans ?_ (b.constr_basis ℚ _ i).symm
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (hg (single i)) _)
    exact congrArg g.hom ((congrArg b (hel i)).symm.trans (hα1 _ _).symm)

/-- The countable parts are `ℵ₁`-filtered. -/
theorem isCardinalFiltered_part (I : Type) :
    SSet.IsCardinalFiltered.{0} ℵ₁ (nerve (Part I)) :=
  (isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS => by
    have : Countable S := Cardinal.mk_le_aleph0_iff.1 (Cardinal.lt_aleph_one_iff.1 (by
      simpa [HasCardinalLT] using hS))
    exact ⟨ULift.up ⟨⋃ F : S, F.1.down.1, Set.countable_iUnion fun F => F.1.down.2⟩,
      fun F hF => Set.subset_iUnion (fun F : S => F.1.down.1) ⟨F, hF⟩⟩

end CountableParts

/-- A small set of `ℵ₁`-compact spaces generates under `ℵ₁`-filtered colimits. -/
theorem exists_generators :
    ∃ S : Set ((nerve Vect) _⦋0⦌), Small.{0} S ∧
      (∀ s ∈ S, SSet.IsCardinalCompact.{0} ℵ₁ s) ∧
      ∀ x : (nerve Vect) _⦋0⦌, ∃ (K : SSet.{1}) (_ : ∀ n, Small.{0} (K.obj n))
        (p : K ⟶ nerve Vect) (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{0} ℵ₁ K ∧
          (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ SSet.IsColimitCocone c ∧ coconeApex c = x := by
  refine ⟨Set.range fun s : Set ℕ => nerveEquiv.symm (free s), small_range _, ?_, fun x => ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact isCardinalCompact_free _
  obtain ⟨M, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨c, hc, hx⟩ := exists_isColimitCocone_parts (Module.Basis.ofVectorSpace ℚ M)
  exact ⟨_, fun n => small_nerve_obj _ n, parts _, c, isCardinalFiltered_part _,
    fun k => ⟨_, nerveEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)⟩, hc, hx⟩

/-- The mapping spaces of the nerve are small. -/
theorem exists_small_isWeakEquivalence_homSpace (x y : (nerve Vect) _⦋0⦌) :
    ∃ (Y : SSet.{1}) (_ : ∀ n, Small.{0} (Y.obj n)) (f : Y ⟶ SSet.homSpace (nerve Vect) x y),
      SSet.IsWeakEquivalence f := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  exact ⟨_, small_homSpace_nerve_obj.{0, 0, 1} a b, 𝟙 _, isWeakEquivalence_of_isIso _⟩

end FoundationalLemmas.TensorPresentable.RatVect
