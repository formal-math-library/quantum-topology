import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Annulus
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Equator

/-!
# The space of the sphere with one circle

The cylinder on the sphere with one circle has an annulus of six triangles as its surface.  Its
value is a linear map onto a copy of the centre of the algebra of the circle.

## Main results

* `FurtherTheory.EulerExamples.Equator.range_value`: the range of the value of this cylinder.
* `FurtherTheory.EulerExamples.Equator.nonempty_range_equiv_center`: it is a copy of the centre.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace FurtherTheory.EulerExamples.Equator

/-! ### The triangles -/

/-- The vertices of the triangles, in cyclic order. -/
abbrev corner : Fin 6 → Fin 3 → ℕ :=
  ![![0, 1, 4], ![0, 3, 4], ![3, 4, 7], ![3, 6, 7], ![0, 6, 7], ![0, 1, 7]]

/-- The triangles. -/
abbrev triangle (i : Fin 6) : Finset ℕ :=
  univ.image (corner i)

variable {k : Type u} [Field k] (σ : SurfaceLabel k)

/-- The cylinder on the sphere with one circle. -/
abbrev slab : StratifiedComplex (eulerRTData k).Label 0 :=
  (thinCylinder (equatorObj σ)).complex

variable {σ}

theorem label_slab {s : Finset ℕ} {x : Σ i, (eulerRTData k).Label i}
    (h : (slab σ).label s = some x) : (equatorObj σ).complex.label (s.image (· / 3)) = some x ∧
      (∀ p ∈ s, p % 3 ≠ 2) ∧ ∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3 := by
  have hs : s ∈ (stage (equatorObj σ).complex 0 ∅).faces :=
    mem_faces.2 (Option.isSome_of_eq_some h)
  obtain ⟨⟨-, h₁⟩, h₂⟩ := mem_faces_stage.1 hs
  exact ⟨(label_stage hs).symm.trans h, fun p hp => (h₂ p hp).1, h₁⟩

theorem label_triangle {s : Finset ℕ} {i : Fin 6} (hs : s.Nonempty) (hi : s ⊆ triangle i) :
    (slab σ).label s = some ⟨2, σ⟩ := by
  have key : ∀ i, (triangle i).image (· / 3) ⊆ range 3 ∧ ¬ range 3 ⊆ (triangle i).image (· / 3) ∧
      ∀ p ∈ triangle i, p % 3 ≠ 2 ∧ ∀ q ∈ triangle i, p % 3 < q % 3 → p / 3 ≤ q / 3 := by decide
  obtain ⟨h₁, h₂, h₃⟩ := key i
  have hs₁ : s.image (· / 3) ⊆ range 3 := (image_subset_image hi).trans h₁
  have hn {v} (hv : 3 ≤ v) : v ∉ s.image (· / 3) := fun h => by
    have := mem_range.1 (hs₁ h)
    omega
  have hl : (equatorObj σ).complex.label (s.image (· / 3)) = some ⟨2, σ⟩ := by
    rw [label_equator, if_pos ⟨hs.image _, hs₁.trans (range_mono (by decide)),
      fun h => h₂ (h.trans (image_subset_image hi)), fun h => hn le_rfl (h (by simp))⟩,
      if_neg (hn le_rfl), if_neg (hn (by decide))]
    rfl
  refine (label_stage (mem_faces_stage.2 ⟨⟨mem_faces.2 (Option.isSome_of_eq_some hl),
    fun p hp q hq => (h₃ p (hi hp)).2 q (hi hq)⟩, fun p hp =>
      ⟨(h₃ p (hi hp)).1, fun _ => notMem_empty _⟩⟩)).trans hl

theorem eq_of_label {s : Finset ℕ} {τ : SurfaceLabel k} (h : (slab σ).label s = some ⟨2, τ⟩) :
    τ = σ ∧ ∃ i, s ⊆ triangle i := by
  obtain ⟨h, h₁, h₂⟩ := label_slab h
  rw [label_equator] at h
  split_ifs at h with h₀ h₃ h₄
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
  · refine ⟨(eq_of_heq (Sigma.mk.inj_iff.1 (Option.some_inj.1 h)).2).symm, ?_⟩
    have key : ∀ s ∈ ({0, 1, 3, 4, 6, 7} : Finset ℕ).powerset,
        (∀ p ∈ s, ∀ q ∈ s, p % 3 < q % 3 → p / 3 ≤ q / 3) → ¬ range 3 ⊆ s.image (· / 3) →
          ∃ i, s ⊆ triangle i := by decide +kernel
    refine key s (mem_powerset.2 fun p hp => ?_) h₂ h₀.2.2.1
    have hm : p / 3 ∈ s.image (· / 3) := mem_image_of_mem _ hp
    have h5 := mem_range.1 (h₀.2.1 hm)
    have h3 : p / 3 ≠ 3 := fun h => h₃ (by rwa [h] at hm)
    have h4 : p / 3 ≠ 4 := fun h => h₄ (by rwa [h] at hm)
    have := h₁ p hp
    simp only [mem_insert, mem_singleton]
    omega

instance : IsEmpty (LineCell (slab σ)) := ⟨fun e => by
  have h := (label_slab e.label_eq).1
  rw [label_equator] at h
  split_ifs at h
  all_goals exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])⟩

variable (σ)

/-- The triangles. -/
def panel (i : Fin 6) : SurfaceCell (slab σ) :=
  .mk (triangle i) σ (label_triangle (univ_nonempty.image _) Subset.rfl) (by revert i; decide)

theorem panel_bijective : Function.Bijective (panel σ) := by
  refine ⟨fun i j h => (by decide : ∀ i j, triangle i = triangle j → i = j) i j
    (congrArg SurfaceCell.cell h), fun t => ?_⟩
  obtain ⟨i, hi⟩ := (eq_of_label t.label_eq).2
  exact ⟨i, SurfaceCell.ext_cell (eq_of_subset_of_card_le hi
    ((panel σ i).card_eq.trans t.card_eq.symm).le).symm⟩

/-- The edge of a triangle opposite to its vertex with a given number. -/
abbrev edge (p : Fin 6 × Fin 3) : Finset ℕ :=
  (triangle p.1).erase (corner p.1 p.2)

/-- The strand at this edge. -/
def strand (p : Fin 6 × Fin 3) : Strand (slab σ) :=
  ⟨panel σ p.1, edge p, erase_subset _ _, by revert p; decide⟩

theorem strand_bijective : Function.Bijective (strand σ) := by
  refine ⟨fun p q h => ?_, fun ⟨t, e, he, hc⟩ => ?_⟩
  · exact (by decide : ∀ p q : Fin 6 × Fin 3, (triangle p.1, edge p) = (triangle q.1, edge q) →
      p = q) p q (congrArg (fun q => (q.1.cell, q.2.1)) h)
  · obtain ⟨i, rfl⟩ := (panel_bijective σ).2 t
    obtain ⟨m, rfl⟩ := (by decide : ∀ i, ∀ e ∈ (triangle i).powerset, e.card = 2 →
      ∃ m, edge (i, m) = e) i e (mem_powerset.2 he) hc
    exact ⟨(i, m), rfl⟩

/-! ### The edges -/

/-- The two strands at each inner edge. -/
def pair : Fin 6 → (Fin 6 × Fin 3) × (Fin 6 × Fin 3) :=
  ![((0, 1), (1, 1)), ((1, 0), (2, 2)), ((2, 1), (3, 1)), ((4, 0), (3, 0)), ((5, 1), (4, 1)),
    ((0, 2), (5, 2))]

/-- They meet there. -/
def strandPair (n : Fin 6) : {q : Strand (slab σ) × Strand (slab σ) // q.1.2.1 = q.2.2.1 ∧
    (∃ τ, (slab σ).label q.1.2.1 = some ⟨2, τ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell} :=
  have h : ∀ n : Fin 6, edge (pair n).1 = edge (pair n).2 ∧
    toColex (triangle (pair n).1.1) < toColex (triangle (pair n).2.1) := by decide
  ⟨(strand σ (pair n).1, strand σ (pair n).2), (h n).1, ⟨σ, label_triangle (card_pos.1
    (two_pos.trans_eq (strand σ (pair n).1).2.2.2.symm)) (erase_subset _ _)⟩, (h n).2⟩

theorem strandPair_bijective : Function.Bijective (strandPair σ) := by
  refine ⟨fun m n h => (by decide : Function.Injective pair) (Prod.ext
    ((strand_bijective σ).1 (congrArg (·.1.1) h)) ((strand_bijective σ).1 (congrArg (·.1.2) h))),
    fun ⟨(q, q'), he, _, hq⟩ => ?_⟩
  obtain ⟨p, rfl⟩ := (strand_bijective σ).2 q
  obtain ⟨p', rfl⟩ := (strand_bijective σ).2 q'
  have key : ∀ p p' : Fin 6 × Fin 3, edge p = edge p' →
      toColex (triangle p.1) < toColex (triangle p'.1) → ∃ n, pair n = (p, p') := by
    decide +kernel
  obtain ⟨n, hn⟩ := key p p' he hq
  exact ⟨n, Subtype.ext (congrArg (Prod.map (strand σ) (strand σ)) hn)⟩

/-- The edges of the circle. -/
abbrev arc : Fin 3 → Finset ℕ :=
  ![{0, 1}, {1, 2}, {0, 2}]

/-- The strands at the incoming circle. -/
abbrev entry : Fin 3 → Fin 6 × Fin 3 :=
  ![(1, 2), (3, 2), (4, 2)]

/-- The strands at the outgoing circle. -/
abbrev exit : Fin 3 → Fin 6 × Fin 3 :=
  ![(0, 0), (2, 0), (5, 0)]

/-- The edges of the circle. -/
def side (i : Fin 3) : SurfaceCell (equatorObj σ).complex :=
  .mk (arc i) σ (by
    have h : ∀ i, ((arc i).Nonempty ∧ arc i ⊆ range 5 ∧ ¬ range 3 ⊆ arc i ∧ ¬ {3, 4} ⊆ arc i) ∧
      3 ∉ arc i ∧ 4 ∉ arc i := by decide
    rw [label_equator, if_pos (h i).1, if_neg (h i).2.1, if_neg (h i).2.2])
    (by revert i; decide)

theorem side_bijective : Function.Bijective (side σ) := by
  refine ⟨fun i j h => (by decide : Function.Injective arc) (congrArg SurfaceCell.cell h),
    fun t => ?_⟩
  have h := t.label_eq
  rw [label_equator] at h
  split_ifs at h with h₀ h₃ h₄
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
  · exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])
  · obtain ⟨i, hi⟩ := (by decide : ∀ s ∈ (range 5).powerset, s.card + 1 = 3 → 3 ∉ s → 4 ∉ s →
      ∃ i, arc i = s) t.cell (mem_powerset.2 h₀.2.1) t.card_eq h₃ h₄
    exact ⟨i, SurfaceCell.ext_cell hi⟩

instance : IsEmpty (LineCell (equatorObj σ).complex) := ⟨fun e => by
  have h := e.label_eq
  rw [label_equator] at h
  split_ifs at h
  all_goals exact absurd (congrArg Sigma.fst (Option.some_inj.1 h)) (by simp [regionLabel])⟩

variable {σ} in
theorem exists_endColouring (r : Fin 3 → Fin σ.rank) :
    ∃ a : EndColouring (equatorObj σ).complex, ∀ i, a.1 (side σ i) = r i := by
  let e := Equiv.ofBijective _ (side_bijective σ)
  exact ⟨(e.piCongrLeft (fun s => Fin s.label.rank) r, isEmptyElim), fun i =>
    e.piCongrLeft_apply_apply (fun s => Fin s.label.rank) r i⟩

/-- The outgoing edges with their strands. -/
def exitPair (i : Fin 3) : {q : SurfaceCell (equatorObj σ).complex × Strand (slab σ) //
    q.1.cell.image (thinCylinder (equatorObj σ)).outMap = q.2.2.1} :=
  ⟨(side σ i, strand σ (exit i)),
    (by decide : ∀ i, (arc i).image (3 * · + 1) = edge (exit i)) i⟩

theorem exitPair_bijective : Function.Bijective (exitPair σ) := by
  refine ⟨fun i j h => (side_bijective σ).1 (congrArg (·.1.1) h), fun ⟨(s, q), h⟩ => ?_⟩
  obtain ⟨i, rfl⟩ := (side_bijective σ).2 s
  obtain ⟨p, rfl⟩ := (strand_bijective σ).2 q
  obtain rfl := (by decide : ∀ i p, (arc i).image (3 * · + 1) = edge p → p = exit i) i p h
  exact ⟨i, rfl⟩

/-! ### The value -/

theorem orient_panel (i : Fin 6) :
    (slab σ).orient (panel σ i).cell = if (i : ℕ) % 2 = 1 then -1 else 1 := by
  have h : ∀ i, Equator.label ((triangle i).image (· / 3)) = some Globe.wall ∧
      ((triangle i).image (· / 3)).card + 1 = (2 : ℕ) + 1 ∧
        sign ((triangle i).image (· / 3)) * (-1) ^ (((triangle i).filter fun p =>
          ∃ q ∈ triangle i, q % 3 < p % 3).card + 1) = if (i : ℕ) % 2 = 1 then -1 else 1 := by
    decide +kernel
  refine (orient_stage ⟨_, (panel σ i).label_eq, (panel σ i).card_eq⟩).trans
    (Eq.trans (congrArg (· * _) ?_) (h i).2.2)
  exact if_pos ⟨Globe.wall, (h i).1, (h i).2.1⟩

theorem orderEmbOfFin_panel (i : Fin 6) (m : Fin 3) :
    (panel σ i).cell.orderEmbOfFin (panel σ i).card_eq m = corner i m :=
  (congrFun (orderEmbOfFin_unique (s := triangle i) (panel σ i).card_eq (f := corner i)
    (fun _ => mem_image_of_mem _ (mem_univ _))
      ((by decide : ∀ i, StrictMono (corner i)) i)) m).symm

variable {σ} {a b : EndColouring (equatorObj σ).complex}

/-- Basis indices on the strands that continue those of the two ends. -/
abbrev Colours (a b : EndColouring (equatorObj σ).complex) : Type (u + 1) :=
  Colouring (slab σ) (thinCylinder (equatorObj σ)).inMap (thinCylinder (equatorObj σ)).outMap a b

/-- The basis indices on the strands. -/
def index (c : Colours a b) (p : Fin 6 × Fin 3) : Fin σ.rank :=
  c.1.1 (strand σ p)

theorem index_entry (c : Colours a b) (i : Fin 3) : index c (entry i) = a.1 (side σ i) :=
  Fin.ext (c.2.1 (side σ i) (strand σ (entry i))
    ((by decide : ∀ i, (arc i).image (3 * ·) = edge (entry i)) i))

theorem index_injective : Function.Injective (index : Colours a b → _) := fun c c' h =>
  Subtype.ext (Prod.ext (funext fun q => by
    obtain ⟨p, rfl⟩ := (strand_bijective σ).2 q
    exact congrFun h p) (Subsingleton.elim _ _))

theorem exists_index {r : Fin 6 × Fin 3 → Fin σ.rank}
    (hr : ∀ i, r (entry i) = a.1 (side σ i)) : ∃ c : Colours a b, index c = r := by
  let e := Equiv.ofBijective _ (strand_bijective σ)
  have he (p) : e.piCongrLeft (fun q => Fin q.1.label.rank) r (strand σ p) = r p :=
    e.piCongrLeft_apply_apply (fun q => Fin q.1.label.rank) r p
  refine ⟨⟨(e.piCongrLeft (fun q => Fin q.1.label.rank) r, isEmptyElim), fun s q h => ?_,
    fun e => isEmptyElim e, fun e => isEmptyElim e, fun e => isEmptyElim e⟩, funext he⟩
  obtain ⟨i, rfl⟩ := (side_bijective σ).2 s
  obtain ⟨p, rfl⟩ := (strand_bijective σ).2 q
  obtain rfl := (by decide : ∀ i p, (arc i).image (3 * ·) = edge p → p = entry i) i p h
  exact congrArg Fin.val ((he _).trans (hr i))

/-- The basis indices at the inner edges and at the outgoing circle. -/
def free {α : Type*} (r : Fin 6 × Fin 3 → α) :
    (α × α) × (α × α) × α × (α × α) × (α × α) × α × (α × α) × (α × α) × α :=
  ((r (0, 2), r (5, 2)), (r (0, 1), r (1, 1)), r (0, 0), (r (1, 0), r (2, 2)),
    (r (2, 1), r (3, 1)), r (2, 0), (r (4, 0), r (3, 0)), (r (5, 1), r (4, 1)), r (5, 0))

theorem free_bijective :
    Function.Bijective fun c : Colours a b => free (index c) := by
  refine ⟨fun c c' h => index_injective (funext fun p => ?_), fun w => ?_⟩
  · have h₀ (i) := (index_entry c i).trans (index_entry c' i).symm
    simp only [free, Prod.mk.injEq] at h
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, ⟨h₆, h₇⟩, ⟨h₈, h₉⟩, h₁₀, ⟨h₁₁, h₁₂⟩, ⟨h₁₃, h₁₄⟩, h₁₅⟩ := h
    obtain ⟨i, m⟩ := p
    fin_cases i <;> fin_cases m
    exacts [h₅, h₃, h₁, h₆, h₄, h₀ 0, h₁₀, h₈, h₇, h₁₂, h₉, h₀ 1, h₁₁, h₁₄, h₀ 2, h₁₅, h₁₃, h₂]
  · obtain ⟨e₅, e₀, o₀, e₁, e₂, o₁, e₃, e₄, o₂⟩ := w
    let a' (i : Fin 3) : Fin σ.rank := a.1 (side σ i)
    obtain ⟨c, hc⟩ := exists_index (a := a) (b := b) (r := fun p => ![![o₀, e₀.1, e₅.1],
      ![e₁.1, e₀.2, a' 0], ![o₁, e₂.1, e₁.2], ![e₃.2, e₂.2, a' 1], ![e₃.1, e₄.2, a' 2],
      ![o₂, e₄.1, e₅.2]] p.1 p.2) fun i => by fin_cases i <;> rfl
    exact ⟨c, congrArg free hc⟩

/-- The factor of a triangle. -/
theorem factor_panel (c : Colours a b) (E : Set (Finset ℕ)) (i : Fin 6) :
    (let u := List.ofFn fun m : Fin 3 => (panel σ i).label.vec (c.1.1 ⟨panel σ i,
        (panel σ i).cell.erase ((panel σ i).cell.orderEmbOfFin (panel σ i).card_eq m),
          erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
            (congrArg (· - 1) (panel σ i).card_eq)⟩);
      (panel σ i).label.frobenius.counit (insertion E (panel σ i) *
        (if (slab σ).orient (panel σ i).cell = 1 then u else u.reverse).prod)) =
      σ.frobenius.counit ((show Subalgebra.center k σ.carrier from insertion E (panel σ i)) *
        if (i : ℕ) % 2 = 1 then
          σ.vec (index c (i, 2)) * σ.vec (index c (i, 1)) * σ.vec (index c (i, 0))
        else σ.vec (index c (i, 0)) * σ.vec (index c (i, 1)) * σ.vec (index c (i, 2))) := by
  have hv (m : Fin 3) : (⟨panel σ i, (panel σ i).cell.erase ((panel σ i).cell.orderEmbOfFin
      (panel σ i).card_eq m), erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
        (congrArg (· - 1) (panel σ i).card_eq)⟩ : Strand (slab σ)) = strand σ (i, m) :=
    congrArg (Sigma.mk (panel σ i))
      (Subtype.ext (congrArg (triangle i).erase (orderEmbOfFin_panel σ i m)))
  have hu : (fun m : Fin 3 => (panel σ i).label.vec (c.1.1 ⟨panel σ i,
        (panel σ i).cell.erase ((panel σ i).cell.orderEmbOfFin (panel σ i).card_eq m),
          erase_subset _ _, (card_erase_of_mem (orderEmbOfFin_mem _ _ _)).trans
            (congrArg (· - 1) (panel σ i).card_eq)⟩)) = fun m => σ.vec (index c (i, m)) :=
    funext fun m => congrArg (fun q : Strand (slab σ) => σ.vec (c.1.1 q)) (hv m)
  refine (congrArg (fun u : Fin 3 → σ.carrier => σ.frobenius.counit (
    (show Subalgebra.center k σ.carrier from insertion E (panel σ i)) *
      (if (slab σ).orient (panel σ i).cell = 1 then List.ofFn u else (List.ofFn u).reverse).prod))
        hu).trans ?_
  rw [orient_panel]
  by_cases h : (i : ℕ) % 2 = 1 <;> simp [h, List.ofFn_succ, mul_assoc]

theorem isUnit_insertion (E : Set (Finset ℕ)) (t : SurfaceCell (slab σ)) :
    IsUnit (insertion E t : t.label.carrier) := by
  unfold insertion
  split_ifs
  exacts [(Units.isUnit _).map (Subalgebra.val _), isUnit_one]

/-- The product, around the circle, of what leaves at its edges. -/
def exitVec (b : EndColouring (equatorObj σ).complex) : σ.carrier :=
  σ.copairingVec (b.1 (side σ 0)) * σ.copairingVec (b.1 (side σ 1)) *
    σ.copairingVec (b.1 (side σ 2))

theorem span_exitVec : Submodule.span k (Set.range (exitVec (σ := σ))) = ⊤ := by
  have h := span_mul σ.toSurfaceAlgebra (span_mul σ.toSurfaceAlgebra (span_copairingVec _)
    (span_copairingVec _)) (span_copairingVec _)
  refine eq_top_iff.2 (h.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨⟨⟨i, j⟩, l⟩, rfl⟩
  obtain ⟨a, ha⟩ := exists_endColouring ![i, j, l]
  exact ⟨a, by simp [exitVec, ha]⟩

/-- The vectors of the space of the sphere with one circle are the states of central elements. -/
theorem range_value {μ ν : EndFraming (equatorObj σ).complex}
    (d : Framing (thinCylinder (equatorObj σ)).complex (thinCylinder (equatorObj σ)).inMap
      (thinCylinder (equatorObj σ)).outMap μ ν) :
    LinearMap.range (value d) = LinearMap.range (centralState σ.toSurfaceAlgebra exitVec) := by
  have := finite_endColouring (equatorObj σ).complex
  let _ := Fintype.ofFinite (EndColouring (equatorObj σ).complex)
  let E := ends (equatorObj σ).complex (equatorObj σ).complex (thinCylinder (equatorObj σ)).inMap
    (thinCylinder (equatorObj σ)).outMap
  let z (i : Fin 6) : σ.carrier :=
    (show Subalgebra.center k σ.carrier from insertion E (panel σ i))
  have hz (i) : IsUnit (z i) := isUnit_insertion E (panel σ i)
  let r : k := ∏ᶠ s : {p : Finset ℕ × kˣ // (slab σ).label p.1 = some (regionLabel p.2)},
    ((s.1.2 ^ eulerTerm E 3 s.1.1 : kˣ) : k)
  have hr₀ : r ≠ 0 := finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero)
    fun _ => Units.ne_zero _
  have hl (z : σ.carrier) (hz : IsUnit z) : Function.Surjective (LinearMap.mulLeft k z) :=
    (IsUnit.isUnit_iff_mulLeft_bijective.1 hz).2
  have hr (z : σ.carrier) (hz : IsUnit z) : Function.Surjective (LinearMap.mulRight k z) :=
    (IsUnit.isUnit_iff_mulRight_bijective.1 hz).2
  let a' (a : EndColouring (equatorObj σ).complex) (i : Fin 3) : Fin σ.rank := a.1 (side σ i)
  have hz' (i) : z i ∈ Subalgebra.center k σ.carrier :=
    (show Subalgebra.center k σ.carrier from insertion E (panel σ i)).2
  refine range_eq_range_centralState σ.toSurfaceAlgebra
    (u := fun a => σ.vec (a' a 2) * z 4 * (z 3 * σ.vec (a' a 1) * (z 1 * σ.vec (a' a 0))) *
      (z 0 * z 2 * z 5)) ?_ hr₀ fun f b => ?_
  · have h := span_comp _ (span_mul σ.toSurfaceAlgebra (span_comp _ (span_vec _) (hr (z 4) (hz 4)))
      (span_mul σ.toSurfaceAlgebra (span_comp _ (span_vec _) (hl (z 3) (hz 3)))
        (span_comp _ (span_vec _) (hl (z 1) (hz 1))))) (hr _ (((hz 0).mul (hz 2)).mul (hz 5)))
    refine eq_top_iff.2 (h.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨⟨i, j, l⟩, rfl⟩
    obtain ⟨a, ha⟩ := exists_endColouring ![l, j, i]
    exact ⟨a, by simp [a', ha, mul_assoc]⟩
  have hb (p q t : σ.carrier) :
      z 0 * p * (z 2 * q) * (t * z 5) = z 0 * z 2 * z 5 * (p * q * t) := by
    have hc (x) (i) : x * z i = z i * x := Subalgebra.mem_center_iff.1 (hz' i) x
    rw [hc t, ← mul_assoc, mul_assoc (z 0), ← mul_assoc p, hc p, mul_assoc (z 0), mul_assoc (z 2),
      mul_assoc (z 2), hc (p * q)]
    simp only [mul_assoc]
  refine sum_congr rfl fun a _ => congrArg (· * f a) (congrArg₂ (· * ·) rfl ?_)
  rw [mul_assoc _ (z 0 * z 2 * z 5), ← toCenter_mul _ (mul_mem (mul_mem (hz' 0) (hz' 2)) (hz' 5)),
    exitVec, ← hb]
  refine Eq.trans ?_ (sum_annulus σ.toSurfaceAlgebra z (fun i => a' a i) fun i => a' b i)
  simp only [← Fintype.sum_prod_type']
  refine (finsum_eq_of_bijective _ free_bijective fun c => ?_).trans (finsum_eq_sum_of_fintype _)
  let F (i : Fin 6) : k := σ.frobenius.counit (z i * if (i : ℕ) % 2 = 1 then
    σ.vec (index c (i, 2)) * σ.vec (index c (i, 1)) * σ.vec (index c (i, 0))
    else σ.vec (index c (i, 0)) * σ.vec (index c (i, 1)) * σ.vec (index c (i, 2)))
  let H (n : Fin 6) : k := σ.coord (index c (pair n).2) (σ.copairingVec (index c (pair n).1))
  let X (i : Fin 3) : k := σ.coord (a' b i) (σ.copairingVec (index c (exit i)))
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (x' := ∏ i, F i)
    (y' := ∏ n, H n)
    ((finprod_eq_of_bijective _ (panel_bijective σ) fun i => (factor_panel c E i).symm).symm.trans
      (finprod_eq_prod_of_fintype _))
    ((finprod_eq_of_bijective (f := H) _ (strandPair_bijective σ) fun n => rfl).symm.trans
      (finprod_eq_prod_of_fintype _))) (y' := ∏ i, X i)
    ((finprod_eq_of_bijective (f := X) _ (exitPair_bijective σ) fun n => rfl).symm.trans
      (finprod_eq_prod_of_fintype _))) (finprod_of_isEmpty _)).trans ?_
  rw [Fin.prod_univ_six, Fin.prod_univ_six, Fin.prod_univ_three, mul_one]
  have e (i : Fin 3) : a' a i = index c (entry i) := (index_entry c i).symm
  have f₀ : F 0 = σ.frobenius.counit (z 0 * σ.vec (index c (0, 0)) *
      (σ.vec (index c (0, 1)) * σ.vec (index c (0, 2)))) := by
    simp [F, mul_assoc]
  have f₁ : F 1 = σ.frobenius.counit (z 1 * σ.vec (a' a 0) * σ.vec (index c (1, 1)) *
      σ.vec (index c (1, 0))) := by
    simp [F, e, mul_assoc]
  have f₂ : F 2 = σ.frobenius.counit (z 2 * σ.vec (index c (2, 0)) *
      (σ.vec (index c (2, 1)) * σ.vec (index c (2, 2)))) := by
    simp [F, mul_assoc]
  have f₃ : F 3 = σ.frobenius.counit (z 3 * σ.vec (a' a 1) * σ.vec (index c (3, 1)) *
      σ.vec (index c (3, 0))) := by
    simp [F, e, mul_assoc]
  have f₄ : F 4 = σ.frobenius.counit (σ.vec (index c (4, 0)) * σ.vec (index c (4, 1)) *
      (σ.vec (a' a 2) * z 4)) := by
    simp [F, e, mul_assoc, σ.frobenius.counit_mul_comm (z 4)]
  have f₅ : F 5 = σ.frobenius.counit (σ.vec (index c (5, 2)) * σ.vec (index c (5, 1)) *
      σ.vec (index c (5, 0)) * z 5) := by
    simp [F, mul_assoc, σ.frobenius.counit_mul_comm (z 5)]
  rw [f₀, f₁, f₂, f₃, f₄, f₅]
  change _ * (edgeEntry (index c (0, 1), index c (1, 1)) *
    edgeEntry (index c (1, 0), index c (2, 2)) * edgeEntry (index c (2, 1), index c (3, 1)) *
    edgeEntry (index c (4, 0), index c (3, 0)) * edgeEntry (index c (5, 1), index c (4, 1)) *
    edgeEntry (index c (0, 2), index c (5, 2))) *
    (σ.coord (a' b 0) (σ.copairingVec (index c (0, 0))) *
      σ.coord (a' b 1) (σ.copairingVec (index c (2, 0))) *
      σ.coord (a' b 2) (σ.copairingVec (index c (5, 0)))) = _
  simp only [free]
  ring

/-- **The space of the sphere with one circle** is the centre of the algebra of the circle. -/
theorem nonempty_range_equiv_center {μ ν : EndFraming (equatorObj σ).complex}
    (d : Framing (thinCylinder (equatorObj σ)).complex (thinCylinder (equatorObj σ)).inMap
      (thinCylinder (equatorObj σ)).outMap μ ν) :
    Nonempty (LinearMap.range (value d) ≃ₗ[k] Subalgebra.center k σ.carrier) :=
  ⟨(LinearEquiv.ofEq _ _ (range_value d)).trans
    (LinearEquiv.ofInjective _ (centralState_injective _ span_exitVec)).symm⟩

end FurtherTheory.EulerExamples.Equator
