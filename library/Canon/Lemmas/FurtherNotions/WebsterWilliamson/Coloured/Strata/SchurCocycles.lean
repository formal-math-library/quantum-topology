import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.ProjectorClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.UniversalClasses

/-!
# The Schur basis of the cohomology of varieties of projectors

Let a web have no vertices, and let some indices be cut off one strand on each of some edges. On the
web in which these strands become smaller first, the products of Schur classes of the partitions in
smaller rectangles are a basis. So their cocycles are a basis of the cohomology of the variety of
the projectors to subspaces of the smaller strands.

## Main definition

* `FurtherNotions.WebsterWilliamson.boxes`: families of partitions in rectangles.

## Main result

* `FurtherNotions.WebsterWilliamson.isTorsionBasis_projectorClasses`: the basis.
-/

universe u v w

open CategoryTheory Abelian WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts

noncomputable section

/-- Cocycles stay a basis in another indexing. -/
theorem StatementNotions.EtaleCohomology.FlasqueComplex.IsTorsionBasis.map {k R : Type u}
    [CommRing k] [CommRing R] [Algebra k R] {J : FlasqueComplex.{u, v} k} {N n : ℕ} {Λ Λ' : Type*}
    {c : Λ → J.obj n R} {c' : Λ' → J.obj n R} {T : Finset Λ} (h : J.IsTorsionBasis N n c T)
    (e : Λ ↪ Λ') (hc : ∀ i, c' (e i) = c i) : J.IsTorsionBasis N n c' (T.map e) := by
  refine ⟨fun z hz hz' ↦ ?_, fun a ha i hi ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h.exists_sub z hz hz'
    refine ⟨Function.extend e a 0, ?_⟩
    simpa only [Finset.sum_map, e.injective.extend_apply, hc] using ha
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact h.dvd (fun i ↦ a (e i)) (by simpa only [Finset.sum_map, hc] using ha) j hj

namespace FurtherNotions.WebsterWilliamson

open BlockProjector Web

/-- The partitions of `d / 2` with `I t` parts up to `r t - I t`. -/
def boxes {ι : Type} [Fintype ι] (I r : ι → ℕ) (d : ℕ) : Finset (∀ t, Fin (I t) → ℕ) := by
  classical
  exact {ν ∈ Fintype.piFinset fun t ↦ Fintype.piFinset fun _ ↦ Finset.range (r t + 1 - I t) |
    (∀ t, Antitone (ν t)) ∧ 2 * ∑ t, ∑ i, ν t i = d}

theorem mem_boxes {ι : Type} [Fintype ι] {I r : ι → ℕ} {d : ℕ} {ν : ∀ t, Fin (I t) → ℕ} :
    ν ∈ boxes I r d ↔ (∀ t i, ν t i < r t + 1 - I t) ∧ (∀ t, Antitone (ν t)) ∧
      2 * ∑ t, ∑ i, ν t i = d := by
  simp [boxes]

variable {N : ℕ} {V : Web N} {ι : Type} {m I s : ι → ℕ} {x : ι → V.Edge}
  {col : ∀ t, Fin (m t) ↪ Fin N}

/-- The number of the first columns of a strand. -/
theorem card_refinedBlocks (hx : Function.Injective x)
    (hcol : ∀ t i q, V.edge (x t) (col t i) = V.edge (x t) q ↔ q ∈ Set.range (col t))
    (hs : ∀ t, s t ≤ m t) {t : ι} {i : Fin (m t)} (hi : (i : ℕ) < s t) :
    Fintype.card {q // (V.refined (firstColumns x col s)).edge (x t) q =
      (V.refined (firstColumns x col s)).edge (x t) (col t i)} = s t := by
  rw [Fintype.card_of_subtype (({j | (j : ℕ) < s t} : Finset (Fin (m t))).map (col t)) fun q ↦ ?_,
    Finset.card_map, Fin.card_filter_val_lt, min_eq_right (hs t)]
  have hi' : col t i ∈ firstColumns x col s (x t) := (col_mem_firstColumns_iff hx).2 hi
  refine .trans ?_ (refinedBlocks_eq_iff ..).symm
  simp only [Finset.mem_map, Finset.mem_filter_univ, hi', iff_true]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(hcol t j _).2 ⟨i, rfl⟩, (col_mem_firstColumns_iff hx).2 hj⟩
  · rintro ⟨h, h'⟩
    obtain ⟨j, rfl⟩ := (hcol t i q).1 h.symm
    exact ⟨j, (col_mem_firstColumns_iff hx).1 h', rfl⟩

/-- Cutting strands a second time. -/
theorem isUnion_refined {D : V.Edge → Set (Fin N)} {y : V.Edge} {n : ℕ} {e : Fin n ↪ Fin N}
    (h : (V.refined D).IsUnion y e) (S : V.Edge → Set (Fin N)) :
    ((V.refined S).refined D).IsUnion y e := fun i q hq ↦ by
  have h₁ := (refinedBlocks_eq_iff _ _).1 hq
  exact h i q ((refinedBlocks_eq_iff _ _).2 ⟨((refinedBlocks_eq_iff _ _).1 h₁.1).1, h₁.2⟩)

variable {V' : Web N} [IsEmpty V.Vertex] [Finite V.Edge] [IsEmpty V'.Vertex] [Finite V'.Edge]
  {D : V.Edge → Set (Fin N)} {D' : V'.Edge → Set (Fin N)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (J : UnitsResolution.{0, 0} k) (c : ChernClasses.{w} k F ℓ) [Fintype ι] {r : ι → ℕ}
  {x : ι → V.Edge} {e : ∀ t, Fin (r t) ↪ Fin N} (he : ∀ t, (V.refined D).IsUnion (x t) (e t))

/-- If products of Schur classes are a basis on a web with finer strands, then the inverse images of
their universal cocycles are a basis. -/
theorem isTorsionBasis_of_schurClasses {f : V'.Hom V} (hD : ∀ x, D' (f.edge x) = D x)
    (he' : ∀ t, (V'.refined D').IsUnion (f.edge (x t)) (e t)) {Λ : Type} [Fintype Λ]
    {l : ι → ℕ} (ν : Λ → ∀ t, Fin (l t) → ℕ) (hr : ((V'.fromRefined D').map k).IsSmooth)
    {T : ∀ Y : Sheaf (etaleTopology (V'.stack k) F) (ModuleCat.{0} ℤ_[ℓ]), Λ →
      Module.End ℤ_[ℓ] (Classes ((inverseImage hr ℤ_[ℓ]).obj Y))}
    (hT : ∀ Y i, T Y i = Classes.product (schurClasses c he' (ν i)))
    (h : ∀ Y, Function.Bijective fun y : Λ → Classes Y ↦ ∑ i, T Y i (Classes.pull @hr Y (y i)))
    {a : UniversalRing V.edge D F →ₐ[F] UniversalRing V'.edge D' F}
    (ha : ∀ x, ((universal V.edge D F x).map a.toRingHom).matrix =
      (universal V'.edge D' F (f.edge x)).matrix) {m n : ℕ} {b : ℤ}
    {C : Λ → J.obj n (UniversalRing V.edge D F)}
    (hC : ∀ i, C i = universalCocycle J (projectorClasses c he (ν i)) m b n) :
    J.IsTorsionBasis (ℓ ^ m) n (fun i ↦ J.map n (a.restrictScalars k) (C i))
      {i | 2 * ∑ t, ∑ j, ν i t j = n} := by
  have hf : (f.mapProjectors hD k).IsSmooth := f.isSmooth_mapProjectors _ k
  have hφ : (V'.ofProjectors D' k).IsSmooth := V'.isSmooth_ofProjectors D' k
  have hg : ((f.mapRefined hD).map k).IsSmooth :=
    (f.mapRefined hD).isSmooth_map k (fun a ↦ isEmptyElim (α := V.Vertex) a)
      fun a ↦ isEmptyElim (α := V.Vertex) a
  have key {d : Λ → ℕ} (z : ∀ i, TwistClasses F ℓ (V.projectors D k) (d i))
      {T : ∀ Y : Sheaf (etaleTopology (V'.stack k) F) (ModuleCat.{0} ℤ_[ℓ]), Λ →
        Module.End ℤ_[ℓ] (Classes ((inverseImage hφ ℤ_[ℓ]).obj Y))}
      (hT : ∀ Y i, T Y i = Classes.product ((z i).pull @hf))
      (h : ∀ Y, Function.Bijective fun y : Λ → Classes Y ↦
        ∑ i, T Y i (Classes.pull @hφ Y (y i))) :
      J.IsTorsionBasis (ℓ ^ m) n (fun i ↦ J.map n (a.restrictScalars k)
        (universalCocycle J (z i) m b n)) {i | 2 * d i = n} := by
    simp only [hT] at h
    exact isTorsionBasis_universalCocycle hD @hf z @hφ h ha
  simp only [hC]
  obtain ⟨T', hT'⟩ : ∃ T' : ∀ Y : Sheaf (etaleTopology (V'.stack k) F) (ModuleCat.{0} ℤ_[ℓ]), Λ →
      Module.End ℤ_[ℓ] (Classes ((inverseImage hφ ℤ_[ℓ]).obj Y)),
        ∀ Y i, T' Y i = Classes.product ((projectorClasses c he (ν i)).pull @hf) :=
    ⟨_, fun _ _ ↦ rfl⟩
  refine key _ hT' fun Y ↦ ?_
  simp only [hT', pull_projectorClasses c he _ @hf @hg he']
  simp only [hT] at h
  exact bijective_sum_projectorClasses c he' ν @hr @hφ (h Y)

/-- The universal cocycles of the products of Schur classes are a basis of the cohomology of a
variety of projectors. -/
theorem isTorsionBasis_projectorClasses (hx : Function.Injective x)
    (hD : ∀ y, D y = {q | ∃ t, x t = y ∧ q ∈ Set.range (e t)}) {S : V.Edge → Set (Fin N)}
    (hS : ∀ t i j, (V.refined S).edge (x t) (e t i) = (V.refined S).edge (x t) (e t j))
    {s : ι → ℕ} (hs : ∀ t, r t ≤ s t) (hs' : ∀ t i, Fintype.card
      {q // (V.refined S).edge (x t) q = (V.refined S).edge (x t) (e t i)} = s t)
    {a : UniversalRing V.edge D F →ₐ[F] UniversalRing (V.refined S).edge D F}
    (ha : ∀ y, ((universal V.edge D F y).map a.toRingHom).matrix =
      (universal (V.refined S).edge D F y).matrix) (m n : ℕ) (b : ℤ) :
    J.IsTorsionBasis (ℓ ^ m) n (fun ν ↦ J.map n (a.restrictScalars k)
      (universalCocycle J (projectorClasses c he ν) m b n)) (boxes r s n) := by
  classical
  have : IsEmpty (V.refined S).Vertex := ‹IsEmpty V.Vertex›
  have : Finite (V.refined S).Edge := ‹Finite V.Edge›
  have hr : (((V.refined S).fromRefined D).map k).IsSmooth := (V.refined S).isSmooth_fromRefined D k
  have he' (t) := isUnion_refined (he t) S
  obtain ⟨T, hT⟩ : ∃ T : ∀ Y : Sheaf (etaleTopology ((V.refined S).stack k) F)
      (ModuleCat.{0} ℤ_[ℓ]), Rectangles r s → Module.End ℤ_[ℓ]
        (Classes ((inverseImage hr ℤ_[ℓ]).obj Y)), ∀ Y i, T Y i = Classes.product
          (schurClasses c (x := fun t ↦ ((V.refined S).fromRefined D).edge (x t)) he'
            fun t ↦ Fin.val ∘ (i t).1) := ⟨_, fun _ _ ↦ rfl⟩
  have h₁ (Y) : Function.Bijective fun y : Rectangles r s → Classes Y ↦
      ∑ i, T Y i (Classes.pull @hr Y (y i)) := by
    simp only [hT]
    exact (cuts_fromRefined (W := V.refined S) D).bijective_sum_schurClasses c @hr hx hD hS hs hs'
      he' Y
  obtain ⟨C, hC⟩ : ∃ C : Rectangles r s → J.obj n (UniversalRing V.edge D F), ∀ i, C i =
      universalCocycle J (projectorClasses c he fun t ↦ Fin.val ∘ (i t).1) m b n :=
    ⟨_, fun _ ↦ rfl⟩
  have h₂ := isTorsionBasis_of_schurClasses J c he (f := V.fromRefined S) (fun _ ↦ rfl) he'
    (fun i : Rectangles r s ↦ fun t ↦ Fin.val ∘ (i t).1) @hr hT h₁ ha hC
  let E : Rectangles r s ↪ ∀ t, Fin (r t) → ℕ := ⟨fun i t ↦ Fin.val ∘ (i t).1, fun i i' h ↦
    funext fun t ↦ Subtype.ext (funext fun j ↦ Fin.ext congr($h t j))⟩
  refine (congrArg (J.IsTorsionBasis (ℓ ^ m) n _) (Finset.ext fun ν ↦ ?_)).mp
    (h₂.map E fun i ↦ congrArg (J.map n (a.restrictScalars k)) (hC i).symm)
  simp only [mem_boxes, Finset.mem_map, Finset.mem_filter_univ]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨fun t j ↦ ?_, fun t ↦ Fin.val_strictMono.monotone.comp_antitone (i t).2, hi⟩
    exact (((i t).1 j).2).trans_eq (Nat.sub_add_comm (hs t)).symm
  · rintro ⟨h, h', h''⟩
    exact ⟨fun t ↦ ⟨fun j ↦ ⟨ν t j, (h t j).trans_eq (Nat.sub_add_comm (hs t))⟩,
      fun _ _ hj ↦ h' t hj⟩, h'', rfl⟩

end FurtherNotions.WebsterWilliamson
