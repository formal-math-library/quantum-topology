import Canon.Lemmas.FurtherTheory.StolzTeichner.MapGroupoid

/-!
# The uniqueness of disjoint unions of bordisms

## Main results

* `FurtherTheory.Bordism.Map.exists_comp_eq`: maps of two bordisms factor through their disjoint
  union.
* `FurtherTheory.Bordism.Over.Union.existsUnique_map`: two disjoint unions of the same bordisms over
  a manifold are isomorphic by exactly one compatible map.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold

namespace CSManifold

variable {K L M N : CSManifold.{u}}

/-- A morphism after one from an open subset. -/
theorem LocalHom.comp_toSub_agreeNear {X : Opens K.space} (s : Hom M N) (b : Hom (K.sub X) M)
    {C : Set K.space} (hC : C ⊆ X) :
    ((ofHom s).comp ((ofHom b).comp (toSub X))).AgreeNear C ⟨X, s.comp b⟩ :=
  ((AgreeNear.refl (ofHom s) (A := univ) (subset_univ _)).comp
    (ofHom_comp_agreeNear b (toSub X) hC) (subset_univ _)).trans
      (ofHom_comp_agreeNear s ⟨X, b⟩ hC)

/-- A local morphism agrees with its restriction. -/
theorem LocalHom.restrict_agreeNear (κ : LocalHom M N) {X : Opens M.space} (hX : X ≤ κ.domain)
    {A : Set M.space} (hA : A ⊆ X) :
    AgreeNear A ⟨X, κ.map.comp (M.inclusion hX)⟩ κ :=
  ⟨X, le_rfl, hX, hA, congrArg κ.map.comp (inclusion_comp_inclusion le_rfl hX)⟩

end CSManifold

/-- If two jointly bijective germs factor through two others, so that the second map of the
factorisation is the same, then this map is bijective. -/
theorem CSManifold.Germ.bijective_of_comp {L : Bool → CSManifold.{u}} {M N : CSManifold.{u}}
    {A : ∀ i, Set (L i).space} {P : Set M.space} {C : Set N.space} {σ : Germ P C}
    {p : ∀ i, Germ (A i) P} {g : ∀ i, Germ (A i) C} (e : ∀ i, σ.comp (p i) = g i)
    (hp : Function.Bijective (Sum.elim (p false).toFun (p true).toFun))
    (hg : Function.Bijective (Sum.elim (g false).toFun (g true).toFun)) :
    Function.Bijective σ.toFun := by
  refine (Function.Bijective.of_comp_iff _ hp).1 ((congrArg Function.Bijective (funext ?_)).mp hg)
  have h (i x) : (g i).toFun x = σ.toFun ((p i).toFun x) :=
    (congrArg (Germ.toFun · x) (e i).symm).trans (Germ.toFun_comp σ (p i) x)
  rintro (x | x)
  exacts [h _ x, h _ x]

variable {S : CSManifold.{0}}

namespace EuclideanFamily

/-- If two isometric germs are jointly bijective, other isometric germs on the same sets factor
through them. -/
theorem exists_comp_eq {Y : Bool → EuclideanFamily S} {Z Z' : EuclideanFamily S}
    {A : ∀ i, Set (Y i).total.space} {C : Set Z.total.space} {C' : Set Z'.total.space}
    {g : ∀ i, Germ (A i) C} {g' : ∀ i, Germ (A i) C'}
    (hg : ∀ i, IsIsometricGerm (.id S) (Y i) Z (g i))
    (hg' : ∀ i, IsIsometricGerm (.id S) (Y i) Z' (g' i))
    (hA : ∀ i, IsProperMap fun x : A i => (Y i).proj x.1)
    (h : Function.Bijective (Sum.elim (g false).toFun (g true).toFun)) :
    ∃ φ : Germ C C', IsIsometricGerm (.id S) Z Z' φ ∧ ∀ i, φ.comp (g i) = g' i := by
  choose κ hκ hκi using hg
  choose κ' hκ' hκi' using hg'
  let U (i) : Opens (Y i).total.space := (κ i).1.domain ⊓ (κ' i).1.domain
  have hU (i) : A i ⊆ U i := subset_inter (κ i).2.1 (κ' i).2.1
  obtain ⟨M, a, ha, -⟩ := exists_isCoproduct fun i => (Y i).sub (U i)
  let P : Set M.total.space := ⋃ i, (a i).map '' (Subtype.val ⁻¹' A i)
  have hP (i) : (a i).map ⁻¹' P = Subtype.val ⁻¹' A i := ha.preimage_iUnion _ i
  let p (i) : Germ (A i) P := Quot.mk _ ⟨(LocalHom.ofHom (a i).map).comp (.toSub (U i)),
    fun x hx => LocalHom.mem_domain_comp.2 ⟨hU i hx, trivial⟩,
    (LocalHom.image_comp _ _ _).subset.trans ((LocalHom.image_ofHom _ _).subset.trans
      (image_subset_iff.2 ((LocalHom.image_toSub _ _).trans (hP i).symm).subset))⟩
  have key {Z : EuclideanFamily S} {C : Set Z.total.space}
      {κ : ∀ i, {κ : LocalHom (Y i).total Z.total // A i ⊆ κ.domain ∧ κ.image (A i) ⊆ C}}
      (hκ : ∀ i, IsIsometry (.id S) (Y i) Z (κ i).1) (hκU : ∀ i, U i ≤ (κ i).1.domain) :
      ∃ σ : Germ P C, IsIsometricGerm (.id S) M Z σ ∧ ∀ i, σ.comp (p i) = Quot.mk _ (κ i) := by
    obtain ⟨s, hs⟩ := exists_isometry ha fun i => (hκ i).restrict (hκU i)
    refine ⟨Quot.mk _ ⟨.ofHom s.map, fun _ _ => trivial, ?_⟩, ⟨_, rfl, s.isIsometry⟩, fun i =>
      Quot.sound ((LocalHom.comp_toSub_agreeNear _ _ (hU i)).trans ?_)⟩
    · refine (LocalHom.image_ofHom _ _).subset.trans (image_subset_iff.2 ?_)
      exact iUnion_subset fun i => image_subset_iff.2 fun x hx => (κ i).2.2 ⟨⟨x.1, hκU i x.2⟩, hx,
        (congrArg (fun k : Hom ((Y i).total.sub (U i)) Z.total => k x) (hs i)).symm⟩
    · exact (hs i) ▸ (κ i).1.restrict_agreeNear (hκU i) (hU i)
  obtain ⟨σ, hσ, e⟩ := key hκi fun i => inf_le_left
  obtain ⟨σ', hσ', e'⟩ := key hκi' fun i => inf_le_right
  let q (i) (x : A i) : P := ⟨(a i).map ⟨x.1, hU i x.2⟩, (hP i).ge x.2⟩
  have hP' : IsProperMap fun x : P => M.proj x.1 := by
    refine isProperMap_of_cover (q := q) (fun i => ((a i).map.toContinuousMap.continuous.comp
      (continuous_inclusion (hU i))).subtype_mk _)
      (M.proj.toContinuousMap.continuous.comp continuous_subtype_val) (fun i => ?_) fun x => ?_
    · exact (congrArg IsProperMap (funext fun x : A i => (a i).proj_apply ⟨x.1, hU i x.2⟩)).mpr
        (hA i)
    · obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 x.2
      exact ⟨i, ⟨y.1, hy⟩, Subtype.ext e⟩
  obtain ⟨t, ht, -, hts⟩ := hσ.exists_inverse hP' (Germ.bijective_of_comp
    (fun i => (e i).trans (hκ i).symm) (ha.bijective_sumElim (f := q)
      (fun i => inclusion_injective (hU i)) (fun i => (range_inclusion _).trans (hP i).symm)
      fun _ _ => rfl) h)
  refine ⟨σ'.comp t, hσ'.comp ht, fun i => ?_⟩
  rw [hκ, hκ', ← e, ← e', Germ.comp_assoc, ← Germ.comp_assoc t, hts, Germ.id_comp]

end EuclideanFamily

namespace Collar

theorem Map.isIsometric {Y Z : Collar S} (φ : Map (.id S) Y Z) : EuclideanFamily.IsIsometricGerm
    (.id S) Y.toEuclideanFamily Z.toEuclideanFamily φ.germ :=
  φ.exists_isMap.imp fun _ h => ⟨h.1, h.2.1⟩

theorem IsMap.restrict {Y Z : Collar S} {κ : LocalHom Y.total Z.total} (h : IsMap (.id S) Y Z κ)
    {U : Opens Y.total.space} (hU : range Y.incl ⊆ U) (hκ : U ≤ κ.domain) :
    IsMap (.id S) (Y.sub hU) Z (.ofHom (h.1.restrict hκ).map) := by
  obtain ⟨hκi, ⟨h', c, hc⟩, hp, hm⟩ := h
  refine isMap_ofHom_iff.2 ⟨⟨c, (congrArg κ.map.comp (inclusion_comp_lift Y.incl hκ _)).trans hc⟩,
    fun x hx => hp ⟨⟨x.1, hκ x.2⟩, hx, rfl⟩, fun x hx => hm ⟨⟨x.1, hκ x.2⟩, hx, rfl⟩⟩

/-- Maps of two collars factor through their disjoint union. -/
theorem exists_comp_eq {Y : Bool → Collar S} {D D' : Collar S} {m : ∀ i, Map (.id S) (Y i) D}
    {m' : ∀ i, Map (.id S) (Y i) D'} (h : (m false).IsUnion (m true)) :
    ∃ φ : Map (.id S) D D', ∀ i, φ.comp (m i) = m' i := by
  choose κ e hκ using fun i => (m i).exists_isMap
  choose κ' e' hκ' using fun i => (m' i).exists_isMap
  let U (i) : Opens (Y i).total.space := (κ i).1.domain ⊓ (κ' i).1.domain
  have hU (i) : range (Y i).incl ⊆ U i := subset_inter (κ i).2.1 (κ' i).2.1
  obtain ⟨P, a, ha, hP, H⟩ := exists_isCoproduct fun i => (Y i).sub (hU i)
  let p (i) : Map (.id S) (Y i) P :=
    Map.comp ⟨Quot.mk _ ⟨_, (hP i).1.mapsTo⟩, _, rfl, (hP i).1⟩ ((Y i).toSub (hU i))
  have key {D : Collar S} {m : ∀ i, Map (.id S) (Y i) D}
      {κ : ∀ i, {κ : LocalHom (Y i).total D.total // range (Y i).incl ⊆ κ.domain ∧
        κ.image (range (Y i).incl) ⊆ range D.incl}} (e : ∀ i, (m i).germ = Quot.mk _ (κ i))
      (hκ : ∀ i, IsMap (.id S) (Y i) D (κ i).1) (hκU : ∀ i, U i ≤ (κ i).1.domain) :
      ∃ σ : Map (.id S) P D, ∀ i, σ.comp (p i) = m i := by
    obtain ⟨s, hs⟩ := EuclideanFamily.exists_isometry ha fun i => (hκ i).1.restrict (hκU i)
    have hsm : IsMap (.id S) P D (.ofHom s.map) := H D s fun i =>
      (congrArg (fun k => IsMap (.id S) ((Y i).sub (hU i)) D (.ofHom k)) (hs i)).mpr
        ((hκ i).restrict (hU i) (hκU i))
    refine ⟨⟨Quot.mk _ ⟨_, hsm.mapsTo⟩, _, rfl, hsm⟩, fun i => Map.ext ?_⟩
    rw [e i]
    exact Quot.sound ((LocalHom.comp_toSub_agreeNear _ _ (hU i)).trans
      ((hs i) ▸ (κ i).1.restrict_agreeNear (hκU i) (hU i)))
  obtain ⟨σ, hσ⟩ := key e hκ fun i => inf_le_left
  obtain ⟨σ', hσ'⟩ := key e' hκ' fun i => inf_le_right
  obtain ⟨t, -, ht⟩ := σ.exists_inverse (Germ.bijective_of_comp
    (fun i => congrArg Map.germ (hσ i)) (ha.bijective_sumElim (f := fun i => (p i).germ.toFun)
      (fun i => inclusion_injective (hU i))
      (fun i => (range_inclusion _).trans ((hP i).2.1.trans (Hom.range_lift _ _)).symm)
      fun _ _ => rfl) h)
  have ht' : t.germ.comp σ.germ = .id _ := congrArg Map.germ ht
  refine ⟨σ'.comp t, fun i => Map.ext ?_⟩
  rw [← hσ, ← hσ']
  change (σ'.germ.comp t.germ).comp (σ.germ.comp (p i).germ) = σ'.germ.comp (p i).germ
  rw [Germ.comp_assoc, ← Germ.comp_assoc t.germ, ht', Germ.id_comp]

end Collar

namespace Bordism

/-- **A disjoint union of bordisms is a coproduct**: maps of the two bordisms factor through it. -/
theorem Map.exists_comp_eq {Y₀ Y₁ : Bool → Collar S} {Z₀ Z₁ Z₀' Z₁' : Collar S}
    {B : ∀ i, Bordism (Y₀ i) (Y₁ i)} {D : Bordism Z₀ Z₁} {D' : Bordism Z₀' Z₁'}
    {m : ∀ i, Map (.id S) (B i) D} {m' : ∀ i, Map (.id S) (B i) D'}
    (h : (m false).IsUnion (m true)) : ∃ φ : Map (.id S) D D', ∀ i, φ.comp (m i) = m' i := by
  obtain ⟨φ, hφ, e⟩ := EuclideanFamily.exists_comp_eq (fun i => (m i).isIsometric)
    (fun i => (m' i).isIsometric) (fun i => (B i).isProperMap_core) h.2.2
  obtain ⟨φ₀, e₀⟩ := Collar.exists_comp_eq (m := fun i => (m i).onSource)
    (m' := fun i => (m' i).onSource) h.1
  obtain ⟨φ₁, e₁⟩ := Collar.exists_comp_eq (m := fun i => (m i).onTarget)
    (m' := fun i => (m' i).onTarget) h.2.1
  have key {Y : Bool → Collar S} {Z Z' : Collar S} {n : ∀ i, Collar.Map (.id S) (Y i) Z}
      {n' : ∀ i, Collar.Map (.id S) (Y i) Z'} (hn : (n false).IsUnion (n true))
      {ψ : Collar.Map (.id S) Z Z'} (hψ : ∀ i, ψ.comp (n i) = n' i)
      {j : ∀ i, Germ (range (Y i).incl) (B i).core} {k : Germ (range Z.incl) D.core}
      {k' : Germ (range Z'.incl) D'.core} (h : ∀ i, k.comp (n i).germ = (m i).onSurface.comp (j i))
      (h' : ∀ i, k'.comp (n' i).germ = (m' i).onSurface.comp (j i)) :
      k'.comp ψ.germ = φ.comp k := by
    have h (i) : (k'.comp ψ.germ).comp (n i).germ = (φ.comp k).comp (n i).germ := by
      rw [Germ.comp_assoc, Germ.comp_assoc, h, ← Germ.comp_assoc φ, e, ← h', ← hψ]
      rfl
    exact Germ.ext_of_cover (n false).isIsometric (n true).isIsometric
      (fun b => ((Sum.elim_range _ _).symm.trans hn.2.range_eq).ge (mem_univ b)) (h _) (h _)
  exact ⟨⟨φ, hφ, φ₀, φ₁, key h.1 e₀ (fun i => (m i).incoming_comp) fun i => (m' i).incoming_comp,
    key h.2.1 e₁ (fun i => (m i).outgoing_comp) fun i => (m' i).outgoing_comp⟩,
      fun i => Map.ext_onSurface (e i)⟩

end Bordism

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

/-- **The disjoint union of two bordisms over a manifold is unique**: between two such unions there
is exactly one map that is compatible with the maps of the two bordisms. -/
theorem Bordism.Over.Union.existsUnique_map {A₀ A₁ C₀ C₁ D₀ D₁ D₀' D₁' : Collar.Over I X S}
    {B : Over A₀ A₁} {C : Over C₀ C₁} {D : Over D₀ D₁} {D' : Over D₀' D₁'} (w : Union B C D)
    (w' : Union B C D') : ∃! φ : Map (.id S) D D',
      φ.toMap.comp w.left = w'.left ∧ φ.toMap.comp w.right = w'.right := by
  let F : Bool → Σ A : Collar.Over I X S × Collar.Over I X S, Over A.1 A.2 :=
    Bool.rec ⟨(A₀, A₁), B⟩ ⟨(C₀, C₁), C⟩
  let m (i) : Bordism.Map (.id S) (F i).2.toBordism D.toBordism := Bool.rec w.left w.right i
  let m' (i) : Bordism.Map (.id S) (F i).2.toBordism D'.toBordism := Bool.rec w'.left w'.right i
  obtain ⟨φ, e⟩ := Bordism.Map.exists_comp_eq (m := m) (m' := m') w.isUnion
  have h (i) : φ.onSurface.comp (m i).onSurface = (m' i).onSurface :=
    congrArg Bordism.Map.onSurface (e i)
  have hc (b) : b ∈ range w.left.onSurface.toFun ∨ b ∈ range w.right.onSurface.toFun :=
    ((Sum.elim_range _ _).symm.trans w.isUnion.2.2.2.range_eq).ge (mem_univ b)
  refine ⟨⟨φ, φ.isFibrewise_iff.2 ⟨?_, ?_, ?_⟩, ?_⟩, ⟨e false, e true⟩, fun ⟨χ, _, _⟩ hχ => ?_⟩
  · exact Germ.bijective_of_comp (p := fun i => (m i).onSource.germ)
      (g := fun i => (m' i).onSource.germ) (fun i => congrArg (fun m => m.onSource.germ) (e i))
      w.isUnion.1 w'.isUnion.1
  · exact Germ.bijective_of_comp (p := fun i => (m i).onTarget.germ)
      (g := fun i => (m' i).onTarget.germ) (fun i => congrArg (fun m => m.onTarget.germ) (e i))
      w.isUnion.2.1 w'.isUnion.2.1
  · exact Germ.bijective_of_comp h w.isUnion.2.2 w'.isUnion.2.2
  · exact Germ.isOver_of_cover w.left.isIsometric w.right.isIsometric hc w.isOver_left
      w.isOver_right (h false ▸ w'.isOver_left) (h true ▸ w'.isOver_right)
  · obtain rfl : χ = φ := Bordism.Map.ext_onSurface (Germ.ext_of_cover w.left.isIsometric
      w.right.isIsometric hc ((congrArg Bordism.Map.onSurface hχ.1).trans (h false).symm)
      ((congrArg Bordism.Map.onSurface hχ.2).trans (h true).symm))
    rfl

end

end FurtherTheory
