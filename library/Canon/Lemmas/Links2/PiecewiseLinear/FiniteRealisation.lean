import Canon.Lemmas.SimplicialComplex.BistellarPL
import Canon.Lemmas.SimplicialComplex.OnFinsuppLink

/-!
# Realisations of finite complexes in spaces of finite dimension

A finite abstract simplicial complex is realised in a space `Fin n → ℝ`. Whether it is a
combinatorial manifold with boundary can be seen on every realisation.

## Main results

* `PreAbstractSimplicialComplex.exists_realisation`: the realisation.
* `PreAbstractSimplicialComplex.isCombinatorialManifoldWithBoundary_iff_of_image`: independence of
  the realisation.
-/

open Geometry Geometry.SimplicialComplex

namespace PreAbstractSimplicialComplex

variable {α : Type*} [DecidableEq α] {P : PreAbstractSimplicialComplex α}

/-- A finite complex has a realisation in a space of finite dimension: a complex there whose faces
are the images of its simplices under a map that is one-to-one on the vertices. -/
theorem exists_realisation (hP : P.faces.Finite) :
    ∃ (n : ℕ) (φ : α → Fin n → ℝ) (K : SimplicialComplex ℝ (Fin n → ℝ)),
      Set.InjOn φ {i | {i} ∈ P.faces} ∧ K.faces = (fun s => s.image φ) '' P.faces := by
  classical
  let V := hP.toFinset.biUnion id
  let e := V.equivFin
  let φ : α → Fin V.card → ℝ := fun i => if hi : i ∈ V then Pi.single (e ⟨i, hi⟩) 1 else 0
  have hφ : ∀ i (hi : i ∈ V), φ i = Pi.single (e ⟨i, hi⟩) 1 := fun i hi => dif_pos hi
  have hV : ∀ s ∈ P.faces, ∀ i ∈ s, i ∈ V := fun s hs i hi =>
    Finset.mem_biUnion.2 ⟨s, hP.mem_toFinset.2 hs, hi⟩
  refine ⟨V.card, φ, ofAffineIndependent (P.map φ) ?_, fun i hi j hj h => ?_, rfl⟩
  · refine (Pi.linearIndependent_single_one (Fin V.card) ℝ).affineIndependent.range.mono
      (Set.iUnion₂_subset ?_)
    rintro _ ⟨s, hs, rfl⟩ x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    exact ⟨e ⟨i, hV s hs i hi⟩, (hφ i (hV s hs i hi)).symm⟩
  · have hi' := hV _ hi i (Finset.mem_singleton_self i)
    have hj' := hV _ hj j (Finset.mem_singleton_self j)
    rw [hφ i hi', hφ j hj'] at h
    have := (Pi.linearIndependent_single_one (Fin V.card) ℝ).injective h
    exact congrArg Subtype.val (e.injective this)

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {φ : α → E}
  {K : SimplicialComplex ℝ E}

/-- The faces of the link of a vertex in a realisation are the images of the simplices of the link
in the abstract complex. -/
theorem faces_link_of_image (hφ : Set.InjOn φ {i | {i} ∈ P.faces})
    (hK : K.faces = (fun s => s.image φ) '' P.faces) {v : α} (hv : {v} ∈ P.faces) :
    (K.link {φ v}).faces = (fun s => s.image φ) '' (P.link {v}).faces := by
  have hvert : ∀ s ∈ P.faces, (s : Set α) ⊆ {i | {i} ∈ P.faces} := fun s hs i hi =>
    (P.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hi) (Finset.singleton_nonempty i)
  have hmem : ∀ s ∈ P.faces, φ v ∈ s.image φ ↔ v ∈ s := fun s hs => by
    rw [← Finset.mem_coe, Finset.coe_image, hφ.mem_image_iff (hvert s hs) hv, Finset.mem_coe]
  ext t
  constructor
  · rintro ⟨ht, hd, hu⟩
    rw [hK] at ht hu
    obtain ⟨s, hs, rfl⟩ := ht
    obtain ⟨u, hu, hus⟩ := hu
    have hvs : v ∉ s := fun h => Finset.disjoint_singleton_left.1 hd ((hmem s hs).2 h)
    have hvs' : ((s ∪ {v} : Finset α) : Set α) ⊆ {i | {i} ∈ P.faces} := by
      rw [Finset.coe_union, Finset.coe_singleton]
      exact Set.union_subset (hvert s hs) (Set.singleton_subset_iff.2 hv)
    have : u = s ∪ {v} := by
      rw [← Finset.coe_inj, ← hφ.image_eq_image_iff (hvert u hu) hvs', ← Finset.coe_image,
        ← Finset.coe_image, Finset.coe_inj, Finset.image_union, Finset.image_singleton,
        Finset.union_comm]
      exact hus
    exact ⟨s, ⟨(P.isRelLowerSet_faces hs).1, Finset.disjoint_singleton_right.2 hvs, this ▸ hu⟩, rfl⟩
  · rintro ⟨s, ⟨hne, hd, hu⟩, rfl⟩
    have hs : s ∈ P.faces := (P.isRelLowerSet_faces hu).2 Finset.subset_union_left hne
    refine ⟨hK ▸ ⟨s, hs, rfl⟩, Finset.disjoint_singleton_left.2 fun h =>
      Finset.disjoint_singleton_right.1 hd ((hmem s hs).1 h), hK ▸ ⟨s ∪ {v}, hu, ?_⟩⟩
    show (s ∪ {v}).image φ = {φ v} ∪ s.image φ
    rw [Finset.image_union, Finset.image_singleton, Finset.union_comm]

/-- A realisation of a finite complex is a combinatorial manifold with boundary exactly when the
standard realisations of the links of its vertices are combinatorial spheres and balls. -/
theorem isCombinatorialManifoldWithBoundary_iff_link (hP : P.faces.Finite)
    (hφ : Set.InjOn φ {i | {i} ∈ P.faces}) (hK : K.faces = (fun s => s.image φ) '' P.faces)
    {m : ℕ} :
    K.IsCombinatorialManifoldWithBoundary (m + 1) ↔ ∀ v, {v} ∈ P.faces →
      (onFinsupp (𝕜 := ℝ) (P.link {v})).IsCombinatorialSphere m ∨
        (onFinsupp (𝕜 := ℝ) (P.link {v})).IsCombinatorialBall m := by
  have hlink : ∀ v, {v} ∈ P.faces →
      Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) (P.link {v})) (K.link {φ v})) := by
    intro v hv
    have hsub : (P.link {v}).faces ⊆ P.faces := fun s hs =>
      (P.isRelLowerSet_faces hs.2.2).2 Finset.subset_union_left hs.1
    exact nonempty_plEquiv_of_image (hP.subset hsub) φ _ (hφ.mono fun i hi => hsub hi)
      (faces_link_of_image hφ hK hv)
  constructor
  · rintro ⟨-, h⟩ v hv
    obtain ⟨e⟩ := hlink v hv
    have hv' : {φ v} ∈ K.faces := by
      rw [hK]
      exact ⟨{v}, hv, Finset.image_singleton φ v⟩
    have h' : (K.link {φ v}).IsCombinatorialSphere m ∨ (K.link {φ v}).IsCombinatorialBall m :=
      h _ hv'
    exact h'.imp (fun ⟨f⟩ => ⟨e.trans f⟩) fun ⟨f⟩ => ⟨e.trans f⟩
  · refine fun h => ⟨hK ▸ hP.image _, fun x hx => ?_⟩
    obtain ⟨s, hs, hsx⟩ : {x} ∈ (fun s => s.image φ) '' P.faces := hK ▸ hx
    obtain ⟨v, hv⟩ := (P.isRelLowerSet_faces hs).1
    have hvP : {v} ∈ P.faces :=
      (P.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    obtain rfl : φ v = x := Finset.mem_singleton.1 (hsx ▸ Finset.mem_image_of_mem φ hv)
    obtain ⟨e⟩ := hlink v hvP
    exact (h v hvP).imp (fun ⟨f⟩ => ⟨e.symm.trans f⟩) fun ⟨f⟩ => ⟨e.symm.trans f⟩

/-- The standard realisation of a finite complex is a combinatorial manifold with boundary exactly
when another realisation is one. -/
theorem isCombinatorialManifoldWithBoundary_iff_of_image (hP : P.faces.Finite)
    (hφ : Set.InjOn φ {i | {i} ∈ P.faces}) (hK : K.faces = (fun s => s.image φ) '' P.faces)
    {m : ℕ} :
    K.IsCombinatorialManifoldWithBoundary (m + 1) ↔
      (onFinsupp (𝕜 := ℝ) P).IsCombinatorialManifoldWithBoundary (m + 1) :=
  (isCombinatorialManifoldWithBoundary_iff_link hP hφ hK).trans
    (isCombinatorialManifoldWithBoundary_iff_link hP (single_one_injective (ι := α)).injOn rfl).symm

end PreAbstractSimplicialComplex
