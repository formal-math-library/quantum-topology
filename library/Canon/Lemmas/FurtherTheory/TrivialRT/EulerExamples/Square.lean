import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.Book
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerExamples.MatrixSurface
import Mathlib.Combinatorics.Colex

/-!
# A square in a surface

Two triangles of a surface with a common edge, three other edges as the incoming end and the last
one as the outgoing end.

## Main definitions

* `FurtherTheory.EulerExamples.patch σ c F`: the simplices in the sets of `F`, in a surface
  (`c = 0`) or in an end of it (`c = 1`).

## Main results

* `FurtherTheory.EulerExamples.Square.sum_square`: the value of a square.
-/

open Finset DefectTQFT

universe u

noncomputable section

namespace FurtherTheory.EulerExamples

variable {k : Type u} [Field k] (σ : SurfaceLabel k)

/-- The simplices in the sets of `F`, in a surface (`c = 0`) or in an end of it (`c = 1`). -/
def patch (c : ℕ) (F : Finset (Finset ℕ)) :
    StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) c where
  label s := if s.Nonempty ∧ s.card + c ≤ 3 ∧ ∃ t ∈ F, s ⊆ t then some ⟨2, σ⟩ else none
  label_empty := if_neg fun h => by simpa using h.1
  finite_faces := (F.biUnion powerset).finite_toSet.subset fun s hs => by
    by_contra h
    rw [Set.mem_ofPred_eq, if_neg fun h' => h (mem_biUnion.2 (h'.2.2.imp fun t ht =>
      ⟨ht.1, mem_powerset.2 ht.2⟩))] at hs
    simp at hs
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · rw [if_pos ⟨ht, (Nat.add_le_add_right (card_le_card hts) c).trans h.2.1,
        h.2.2.imp fun r hr => ⟨hr.1, hts.trans hr.2⟩⟩]
      rfl
    · simp at hs
  card_le s x hx := by
    split_ifs at hx with h
    obtain rfl := Option.some_inj.1 hx
    exact h.2.1
  orient _ := 1
  orient_eq_one _ _ := rfl

variable {σ} {c : ℕ} {F : Finset (Finset ℕ)}

theorem label_patch {s : Finset ℕ} (h : s.Nonempty ∧ s.card + c ≤ 3 ∧ ∃ t ∈ F, s ⊆ t) :
    (patch σ c F).label s = some ⟨2, σ⟩ :=
  if_pos h

theorem label_patch_eq {s : Finset ℕ} {x : Σ i, trivialRTLabels k PEmpty.{u + 2} i}
    (h : (patch σ c F).label s = some x) :
    x = ⟨2, σ⟩ ∧ s.Nonempty ∧ s.card + c ≤ 3 ∧ ∃ t ∈ F, s ⊆ t := by
  simp only [patch] at h
  split_ifs at h with h₀
  exact ⟨(Option.some_inj.1 h).symm, h₀⟩

instance : IsEmpty (LineCell (patch σ c F)) := ⟨fun e =>
  absurd (congrArg Sigma.fst (label_patch_eq e.label_eq).1) (by simp)⟩

theorem label_eq_of_patch (t : SurfaceCell (patch σ c F)) : t.label = σ :=
  eq_of_heq (Sigma.mk.inj_iff.1 (label_patch_eq t.label_eq).1).2

theorem rank_patch (t : SurfaceCell (patch σ c F)) : t.label.rank = σ.rank :=
  congrArg (fun A : SurfaceLabel k => A.rank) (label_eq_of_patch t)

theorem cell_mem_of_patch (hF : ∀ t ∈ F, t.card + c = 3) (s : SurfaceCell (patch σ c F)) :
    s.cell ∈ F := by
  obtain ⟨-, -, -, t, ht, hst⟩ := label_patch_eq s.label_eq
  have h₁ := hF t ht
  have h₂ := s.card_eq
  rwa [eq_of_subset_of_card_le hst (by omega)]

namespace Square

/-- The vertices of the triangles. -/
abbrev corners : Fin 2 → Finset ℕ := ![{0, 1, 2}, {0, 2, 3}]

/-- The triangle of a strand. -/
abbrev owner : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]

/-- The edge of a strand. -/
abbrev edge : Fin 6 → Finset ℕ := ![{0, 1}, {1, 2}, {0, 2}, {0, 2}, {0, 3}, {2, 3}]

/-- The incoming edges. -/
abbrev entry : Fin 3 → Finset ℕ := ![{0, 1}, {1, 2}, {2, 3}]

variable (σ)

/-- The square. -/
abbrev square : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 0 :=
  patch σ 0 {{0, 1, 2}, {0, 2, 3}}

/-- The incoming end. -/
abbrev path : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1 :=
  patch σ 1 {{0, 1}, {1, 2}, {2, 3}}

/-- The outgoing end. -/
abbrev side : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1 :=
  patch σ 1 {{0, 3}}

/-- The triangles. -/
def triangle (n : Fin 2) : SurfaceCell (square σ) :=
  .mk (corners n) σ (if_pos (by revert n; decide)) (by revert n; decide)

/-- The incoming edges. -/
def step (n : Fin 3) : SurfaceCell (path σ) :=
  .mk (entry n) σ (if_pos (by revert n; decide)) (by revert n; decide)

/-- The outgoing edge. -/
def last : SurfaceCell (side σ) :=
  .mk {0, 3} σ (if_pos (by decide)) (by decide)

/-- A triangle with one of its edges. -/
abbrev Strand : Type (u + 1) :=
  Σ t : SurfaceCell (square σ), {e : Finset ℕ // e ⊆ t.cell ∧ e.card = 2}

/-- The triangles with their edges. -/
def strand (n : Fin 6) : Strand σ :=
  ⟨triangle σ (owner n), edge n, (by decide : ∀ n, edge n ⊆ corners (owner n)) n,
    by revert n; decide⟩

theorem triangle_bijective : Function.Bijective (triangle σ) := by
  refine ⟨fun i j h => ?_, fun t => ?_⟩
  · exact (by decide : ∀ i j, corners i = corners j → i = j) i j (congrArg SurfaceCell.cell h)
  · obtain ⟨n, hn⟩ := (by decide : ∀ s ∈ ({{0, 1, 2}, {0, 2, 3}} : Finset (Finset ℕ)),
      ∃ n, corners n = s) _ (cell_mem_of_patch (by decide) t)
    exact ⟨n, SurfaceCell.ext_cell hn⟩

theorem step_bijective : Function.Bijective (step σ) := by
  refine ⟨fun i j h => ?_, fun t => ?_⟩
  · exact (by decide : ∀ i j, entry i = entry j → i = j) i j (congrArg SurfaceCell.cell h)
  · obtain ⟨n, hn⟩ := (by decide : ∀ s ∈ ({{0, 1}, {1, 2}, {2, 3}} : Finset (Finset ℕ)),
      ∃ n, entry n = s) _ (cell_mem_of_patch (by decide) t)
    exact ⟨n, SurfaceCell.ext_cell hn⟩

theorem eq_last (t : SurfaceCell (side σ)) : t = last σ :=
  SurfaceCell.ext_cell (mem_singleton.1 (cell_mem_of_patch (by decide) t))

theorem strand_bijective : Function.Bijective (strand σ) := by
  refine ⟨fun i j h => ?_, fun ⟨t, e, he, hc⟩ => ?_⟩
  · exact (by decide : ∀ i j, (corners (owner i), edge i) = (corners (owner j), edge j) → i = j) i j
      (congrArg (fun q => (q.1.cell, q.2.1)) h)
  · obtain ⟨m, rfl⟩ := (triangle_bijective σ).2 t
    obtain ⟨n, rfl, rfl⟩ := (by decide : ∀ m, ∀ e ∈ (corners m).powerset, e.card = 2 →
      ∃ n, owner n = m ∧ edge n = e) m e (mem_powerset.2 he) hc
    exact ⟨n, rfl⟩

/-- A sum over the basis indices on the strands, those at the incoming end being given. -/
theorem finsum_colouring {C : Type*} {u : C → ∀ q : Strand σ, Fin q.1.label.rank}
    (hu : Function.Injective u) {a : Fin 3 → ℕ} (ha : ∀ n, a n < σ.rank)
    (hC : ∀ c, (∃ x, u x = c) ↔ (c (strand σ 0) : ℕ) = a 0 ∧ (c (strand σ 1) : ℕ) = a 1 ∧
      (c (strand σ 5) : ℕ) = a 2) (F : (Fin 6 → ℕ) → k) :
    ∑ᶠ x, F (fun n => u x (strand σ n)) = ∑ i : Fin σ.rank, ∑ j : Fin σ.rank, ∑ l : Fin σ.rank,
      F ![a 0, a 1, i, j, l, a 2] := by
  have hx (x : C) := (hC (u x)).1 ⟨x, rfl⟩
  have hv (x : C) : (fun n => (u x (strand σ n) : ℕ)) = ![a 0, a 1, u x (strand σ 2),
      u x (strand σ 3), u x (strand σ 4), a 2] := funext fun n => by
    fin_cases n
    exacts [(hx x).1, (hx x).2.1, rfl, rfl, rfl, (hx x).2.2]
  refine (finsum_eq_of_bijective (fun x => ((u x (strand σ 2), u x (strand σ 3),
    u x (strand σ 4)) : Fin σ.rank × Fin σ.rank × Fin σ.rank))
      ⟨fun x y h => hu (funext fun q => ?_), fun ⟨i, j, l⟩ => ?_⟩
      (g := fun p => F ![a 0, a 1, p.1, p.2.1, p.2.2, a 2]) fun x => congrArg F (hv x)).trans
        ((finsum_eq_sum_of_fintype _).trans ?_)
  · obtain ⟨n, rfl⟩ := (strand_bijective σ).2 q
    refine Fin.ext ((congrFun (hv x) n).trans (Eq.trans ?_ (congrFun (hv y) n).symm))
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
    exact congrFun (congr (congr (congrArg (fun i j l : Fin σ.rank => (![a 0, a 1, i, j, l, a 2] :
      Fin 6 → ℕ)) h₁) h₂) h₃) n
  · let w : Fin 6 → ℕ := ![a 0, a 1, i, j, l, a 2]
    have hw (n : Fin 6) : w n < σ.rank := by
      fin_cases n
      exacts [ha 0, ha 1, i.2, j.2, l.2, ha 2]
    let e := Equiv.ofBijective _ (strand_bijective σ)
    have he (n : Fin 6) : w (e.symm (strand σ n)) = w n := congrArg w (e.symm_apply_apply n)
    obtain ⟨x, hx⟩ := (hC fun q => ⟨w (e.symm q), (hw _).trans_eq (rank_patch q.1).symm⟩).2
      ⟨he 0, he 1, he 5⟩
    exact ⟨x, Prod.ext (Fin.ext ((congrArg Fin.val (congrFun hx _)).trans (he 2))) (Prod.ext
      (Fin.ext ((congrArg Fin.val (congrFun hx _)).trans (he 3)))
        (Fin.ext ((congrArg Fin.val (congrFun hx _)).trans (he 4))))⟩
  · simp only [Fintype.sum_prod_type]

/-- Basis indices on the incoming end. -/
abbrev PathColouring : Type (u + 1) :=
  (∀ s : SurfaceCell (path σ), Fin s.label.rank) × ∀ p : LineCell (path σ), Fin p.label.rank

theorem pathColouring_bijective : Function.Bijective fun a : PathColouring σ =>
    ((a.1 (step σ 2), a.1 (step σ 1), a.1 (step σ 0)) :
      Fin σ.rank × Fin σ.rank × Fin σ.rank) := by
  refine ⟨fun a b h => Prod.ext (funext fun s => ?_) (Subsingleton.elim _ _), fun ⟨i, j, l⟩ => ?_⟩
  · obtain ⟨n, rfl⟩ := (step_bijective σ).2 s
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
    fin_cases n
    exacts [h₃, h₂, h₁]
  · let e := Equiv.ofBijective _ (step_bijective σ)
    let w : Fin 3 → Fin σ.rank := ![l, j, i]
    have h := e.piCongrLeft_apply_apply (fun s => Fin s.label.rank) w
    exact ⟨(e.piCongrLeft (fun s => Fin s.label.rank) w, isEmptyElim),
      Prod.ext (h 2) (Prod.ext (h 1) (h 0))⟩

/-- A sum over the basis indices on the incoming end gives back a trilinear map. -/
theorem sum_coord [Fintype (PathColouring σ)]
    (T : σ.carrier →ₗ[k] σ.carrier →ₗ[k] σ.carrier →ₗ[k] k) (x : Fin 3 → σ.carrier) :
    ∑ a : PathColouring σ, T (σ.vec (a.1 (step σ 0))) (σ.vec (a.1 (step σ 1)))
      (σ.vec (a.1 (step σ 2))) * ∏ i, σ.coord (a.1 (step σ i)) (x i) = T (x 0) (x 1) (x 2) := by
  have hx (i : Fin 3) : x i = ∑ j : Fin σ.rank, σ.coord j (x i) • σ.vec j := by
    rw [Fin.sum_univ_eq_sum_range fun j => σ.coord j (x i) • σ.vec j]
    exact (σ.toSurfaceAlgebra.sum_coord_smul_vec (x i)).symm
  conv_rhs => rw [hx 0, hx 1, hx 2]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine (Fintype.sum_bijective _ (pathColouring_bijective σ) _ (fun p =>
    T (σ.vec p.2.2) (σ.vec p.2.1) (σ.vec p.1) * (σ.coord p.2.2 (x 0) * σ.coord p.2.1 (x 1) *
      σ.coord p.1 (x 2))) fun a => congrArg _ (Fin.prod_univ_three _)).trans ?_
  simp only [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem finprod_triangle (G : SurfaceCell (square σ) → k) :
    ∏ᶠ t, G t = G (triangle σ 0) * G (triangle σ 1) :=
  (finprod_eq_of_bijective (triangle σ) (triangle_bijective σ) fun _ => rfl).symm.trans
    ((finprod_eq_prod_of_fintype _).trans (Fin.prod_univ_two _))

/-- Two strands that meet at an edge inside the square. -/
abbrev Joint : Type (u + 1) :=
  {q : Strand σ × Strand σ // q.1.2.1 = q.2.2.1 ∧ (∃ τ, (square σ).label q.1.2.1 = some ⟨2, τ⟩) ∧
    toColex q.1.1.cell < toColex q.2.1.cell}

/-- The strands at the common edge of the triangles. -/
def joint : Joint σ :=
  ⟨(strand σ 2, strand σ 3), rfl, ⟨σ, label_patch (s := {0, 2}) (by decide)⟩,
    (by decide : toColex ({0, 1, 2} : Finset ℕ) < toColex {0, 2, 3})⟩

theorem eq_joint (q : Joint σ) : q = joint σ := by
  obtain ⟨⟨r, r'⟩, h, -, h'⟩ := q
  obtain ⟨m, rfl⟩ := (strand_bijective σ).2 r
  obtain ⟨n, rfl⟩ := (strand_bijective σ).2 r'
  obtain ⟨rfl, rfl⟩ := (by decide : ∀ m n, edge m = edge n →
    toColex (corners (owner m)) < toColex (corners (owner n)) → m = 2 ∧ n = 3) m n h h'
  rfl

/-- An edge of the outgoing end with a strand at it. -/
abbrev Exit : Type (u + 1) :=
  {q : SurfaceCell (side σ) × Strand σ // q.1.cell.image id = q.2.2.1}

/-- The outgoing edge with its strand. -/
def exit : Exit σ := ⟨(last σ, strand σ 4), image_id⟩

theorem eq_exit (q : Exit σ) : q = exit σ := by
  obtain ⟨⟨s, r⟩, h⟩ := q
  obtain rfl := eq_last σ s
  obtain ⟨n, rfl⟩ := (strand_bijective σ).2 r
  obtain rfl := (by decide : ∀ n, {0, 3} = edge n → n = 4) n (image_id.symm.trans h)
  rfl

theorem orderEmbOfFin_triangle (m : Fin 2) (i : Fin 3) :
    (triangle σ m).cell.orderEmbOfFin (triangle σ m).card_eq i = ![![0, 1, 2], ![0, 2, 3]] m i :=
  (congrFun (orderEmbOfFin_unique (k := 3) (triangle σ m).card_eq (f := ![![0, 1, 2], ![0, 2, 3]] m)
    ((by decide : ∀ (m : Fin 2) (i : Fin 3), ![![0, 1, 2], ![0, 2, 3]] m i ∈ corners m) m)
      (Fin.strictMono_iff_lt_succ.2 (by revert m; decide))) i).symm

/-- The values of the triangles. -/
theorem finprod_counit
    (c : ∀ q : Strand σ, Fin q.1.label.rank)
    {w : ∀ t : SurfaceCell (square σ), t.label.carrier} {z : Fin 2 → σ.carrier}
    (hz : ∀ n, w (triangle σ n) = z n) :
    (∏ᶠ t : SurfaceCell (square σ),
      let v := List.ofFn fun i : Fin 3 => t.label.vec (c ⟨t, t.cell.erase
        (t.cell.orderEmbOfFin t.card_eq i), erase_subset _ _, (card_erase_of_mem
          (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) t.card_eq)⟩)
      t.label.frobenius.counit
        (w t * (if (square σ).orient t.cell = 1 then v else v.reverse).prod)) =
      σ.frobenius.counit (z 0 * (σ.vec (c (strand σ 1)) * σ.vec (c (strand σ 2)) *
        σ.vec (c (strand σ 0)))) * σ.frobenius.counit (z 1 * (σ.vec (c (strand σ 5)) *
          σ.vec (c (strand σ 4)) * σ.vec (c (strand σ 3)))) := by
  have h (m : Fin 2) (i : Fin 3) (n : Fin 6) (hn : owner n = m)
      (h : (corners m).erase (![![0, 1, 2], ![0, 2, 3]] m i) = edge n) :
      σ.vec (c ⟨triangle σ m, (triangle σ m).cell.erase ((triangle σ m).cell.orderEmbOfFin
        (triangle σ m).card_eq i), erase_subset _ _, (card_erase_of_mem
          (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) (triangle σ m).card_eq)⟩) =
        σ.vec (c (strand σ n)) := by
    obtain rfl := hn
    exact congrArg (fun e => σ.vec (c ⟨triangle σ (owner n), e⟩))
      (Subtype.ext ((congrArg _ (orderEmbOfFin_triangle σ _ i)).trans h))
  have key (z z' x y u : σ.carrier) (v : Fin 3 → σ.carrier) (hz : z' = z) (h₀ : v 0 = x)
      (h₁ : v 1 = y) (h₂ : v 2 = u) : σ.frobenius.counit (z' * (List.ofFn v).prod) =
        σ.frobenius.counit (z * (x * y * u)) := by
    simp [List.ofFn_succ, hz, ← h₀, ← h₁, ← h₂, mul_assoc]
  exact (finprod_triangle σ _).trans (congrArg₂ (· * ·)
    (key _ _ _ _ _ _ (hz 0) (h 0 0 1 rfl (by decide)) (h 0 1 2 rfl (by decide))
      (h 0 2 0 rfl (by decide)))
    (key _ _ _ _ _ _ (hz 1) (h 1 0 5 rfl (by decide)) (h 1 1 4 rfl (by decide))
      (h 1 2 3 rfl (by decide))))

/-- The contraction of a strand with the counit at one end and the vectors `θ` at the other. -/
def contract (θ : ℕ → σ.carrier) (y : σ.carrier) : σ.carrier :=
  ∑ i : Fin σ.rank, σ.frobenius.counit (y * σ.vec i) • θ i

theorem contract_copairingVec (y : σ.carrier) : contract σ σ.copairingVec y = y :=
  sum_counit_smul_copairingVec σ.toSurfaceAlgebra y

/-- The contraction of the tensors of a square. -/
theorem sum_contract (θ η : ℕ → σ.carrier) (z : Fin 2 → σ.carrier) (x : Fin 3 → σ.carrier) (b : ℕ) :
    ∑ i : Fin σ.rank, ∑ j : Fin σ.rank, ∑ l : Fin σ.rank,
      σ.frobenius.counit (z 0 * (x 1 * σ.vec i * x 0)) *
        σ.frobenius.counit (z 1 * (x 2 * σ.vec l * σ.vec j)) * σ.coord j (θ i) * σ.coord b (η l) =
      σ.coord b (contract σ η (contract σ θ (x 0 * z 0 * x 1) * z 1 * x 2)) := by
  have h₀ (a p v q : σ.carrier) : σ.frobenius.counit (a * (p * v * q)) =
      σ.frobenius.counit (q * a * p * v) := by
    rw [← mul_assoc, σ.frobenius.counit_mul_comm]
    simp only [mul_assoc]
  have h₁ (H : σ.carrier →ₗ[k] k) (y : σ.carrier) :
      ∑ j : Fin σ.rank, H (σ.vec j) * σ.coord j y = H y := by
    conv_rhs => rw [← σ.toSurfaceAlgebra.sum_coord_smul_vec y, map_sum]
    rw [← Fin.sum_univ_eq_sum_range fun j => H (σ.coord j y • σ.vec j)]
    exact sum_congr rfl fun j _ => (mul_comm _ _).trans (map_smul H _ _).symm
  have h₂ (H : σ.carrier →ₗ[k] k) (ζ : ℕ → σ.carrier) (y : σ.carrier) :
      ∑ i : Fin σ.rank, σ.frobenius.counit (y * σ.vec i) * H (ζ i) = H (contract σ ζ y) := by
    simp only [contract, map_sum, map_smul, smul_eq_mul]
  let H (l : ℕ) : σ.carrier →ₗ[k] k := σ.frobenius.counit ∘ₗ LinearMap.mulRight k (σ.vec l) ∘ₗ
    LinearMap.mulRight k (x 2) ∘ₗ LinearMap.mulRight k (z 1)
  refine ((sum_congr rfl fun i _ => sum_comm).trans sum_comm).trans (Eq.trans ?_
    (h₂ (σ.coord b) η _))
  refine sum_congr rfl fun l _ => Eq.trans ?_ (congrArg (· * _) (h₂ (H l) θ _))
  rw [sum_mul]
  refine sum_congr rfl fun i _ => Eq.trans ?_ (congrArg (_ * · * _) (h₁ (H l) (θ i)))
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [h₀, h₀]
  exact congrArg (· * _) (mul_assoc _ _ _)

/-- **The value of a square**, with any vectors in place of those of the copairing at its inner edge
and at the outgoing one. -/
theorem sum_square [Fintype (PathColouring σ)] {C : PathColouring σ → Type*}
    {u : ∀ a, C a → ∀ q : Strand σ, Fin q.1.label.rank} (hu : ∀ a, Function.Injective (u a))
    (hC : ∀ a c, (∃ x, u a x = c) ↔ ∀ s q, s.cell.image id = q.2.1 → (c q : ℕ) = a.1 s)
    {w : ∀ t : SurfaceCell (square σ), t.label.carrier} {z : Fin 2 → σ.carrier}
    (hz : ∀ n, w (triangle σ n) = z n) (θ η : ∀ τ : SurfaceLabel k, ℕ → τ.carrier)
    (b : ∀ s : SurfaceCell (side σ), Fin s.label.rank) (x : Fin 3 → σ.carrier) :
    ∑ a, (∑ᶠ c : C a, (∏ᶠ t : SurfaceCell (square σ),
      let v := List.ofFn fun i : Fin 3 => t.label.vec (u a c ⟨t, t.cell.erase
        (t.cell.orderEmbOfFin t.card_eq i), erase_subset _ _, (card_erase_of_mem
          (orderEmbOfFin_mem _ _ _)).trans (congrArg (· - 1) t.card_eq)⟩)
      t.label.frobenius.counit
        (w t * (if (square σ).orient t.cell = 1 then v else v.reverse).prod)) *
      (∏ᶠ q : Joint σ, q.1.1.1.label.coord (u a c q.1.2) (θ q.1.1.1.label (u a c q.1.1))) *
      ∏ᶠ q : Exit σ, q.1.2.1.label.coord (b q.1.1) (η q.1.2.1.label (u a c q.1.2))) *
        ∏ i, σ.coord (a.1 (step σ i)) (x i) =
      σ.coord (b (last σ)) (contract σ (η σ) (contract σ (θ σ) (x 0 * z 0 * x 1) * z 1 * x 2)) := by
  have hC' (a : PathColouring σ) (c) : (∃ x, u a x = c) ↔ (c (strand σ 0) : ℕ) = a.1 (step σ 0) ∧
      (c (strand σ 1) : ℕ) = a.1 (step σ 1) ∧ (c (strand σ 5) : ℕ) = a.1 (step σ 2) := by
    refine (hC a c).trans ⟨fun h => ⟨h _ _ image_id, h _ _ image_id, h _ _ image_id⟩,
      fun h s q hs => ?_⟩
    obtain ⟨m, rfl⟩ := (step_bijective σ).2 s
    obtain ⟨n, rfl⟩ := (strand_bijective σ).2 q
    obtain rfl := (by decide : ∀ m n, entry m = edge n → n = ![0, 1, 5] m) m n
      (image_id.symm.trans hs)
    fin_cases m
    exacts [h.1, h.2.1, h.2.2]
  let L (i j l : ℕ) : σ.carrier →ₗ[k] σ.carrier →ₗ[k] σ.carrier →ₗ[k] k :=
    ((LinearMap.mul k σ.carrier).flip ∘ₗ LinearMap.mulLeft k (σ.vec i)).compr₂
      (LinearMap.toSpanSingleton k (σ.carrier →ₗ[k] k) (σ.frobenius.counit ∘ₗ
        LinearMap.mulLeft k (z 1) ∘ₗ LinearMap.mulRight k (σ.vec l * σ.vec j)) ∘ₗ
          σ.frobenius.counit ∘ₗ LinearMap.mulLeft k (z 0))
  let T : σ.carrier →ₗ[k] σ.carrier →ₗ[k] σ.carrier →ₗ[k] k :=
    ∑ i : Fin σ.rank, ∑ j : Fin σ.rank, ∑ l : Fin σ.rank, 
    (σ.coord j (θ σ i) * σ.coord (b (last σ)) (η σ l)) • L i j l
  have hT (x y v) : T x y v = ∑ i : Fin σ.rank, ∑ j : Fin σ.rank, ∑ l : Fin σ.rank,
      σ.frobenius.counit (z 0 * (y * σ.vec i * x)) *
        σ.frobenius.counit (z 1 * (v * σ.vec l * σ.vec j)) * σ.coord j (θ σ i) *
          σ.coord (b (last σ)) (η σ l) := by
    simp only [T, L, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.compr₂_apply,
      LinearMap.flip_apply, mul_assoc, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.mul_apply', smul_eq_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine (sum_congr rfl fun a _ => congrArg (· * _) ?_).trans ((sum_coord σ T x).trans
    ((hT _ _ _).trans (sum_contract σ _ _ z x _)))
  refine Eq.trans ?_ (hT _ _ _).symm
  refine (finsum_congr fun c => congrArg₂ (· * ·) (congrArg₂ (· * ·) (finprod_counit σ _ hz)
    (finprod_eq_single _ (joint σ) fun q h => absurd (eq_joint σ q) h))
      (finprod_eq_single _ (exit σ) fun q h => absurd (eq_exit σ q) h)).trans ?_
  exact finsum_colouring σ (hu a) (a := fun n => a.1 (step σ n)) (fun n => (a.1 (step σ n)).2)
    (hC' a) fun n => σ.frobenius.counit (z 0 * (σ.vec (n 1) * σ.vec (n 2) * σ.vec (n 0))) *
      σ.frobenius.counit (z 1 * (σ.vec (n 5) * σ.vec (n 4) * σ.vec (n 3))) *
        σ.coord (n 3) (θ σ (n 2)) * σ.coord (b (last σ)) (η σ (n 4))

theorem surfaceJoined_square (t t' : SurfaceCell (square σ)) : SurfaceJoined (square σ) ∅ t t' := by
  obtain ⟨m, rfl⟩ := (triangle_bijective σ).2 t
  obtain ⟨n, rfl⟩ := (triangle_bijective σ).2 t'
  have h := (by decide : ∀ n, {0, 2} ⊆ corners n)
  exact .single ⟨{0, 2}, σ, empty_subset _, h m, h n, rfl, label_patch (by decide)⟩

/-- The first triangle. -/
theorem isMinOn_triangle (n : Fin 2) : IsMinOn (fun t => toColex t.cell)
    {t | SurfaceJoined (square σ) ∅ (triangle σ n) t} (triangle σ n) ↔ n = 0 := by
  rw [← (by decide : ∀ n, (∀ m, toColex (corners n) ≤ toColex (corners m)) ↔ n = 0) n, isMinOn_iff]
  refine ⟨fun h m => h (triangle σ m) (surfaceJoined_square σ _ _), fun h t _ => ?_⟩
  obtain ⟨m, rfl⟩ := (triangle_bijective σ).2 t
  exact h m

/-- A sum over the simplices of the square. -/
theorem finsum_square (t : SurfaceCell (square σ)) (w : Finset ℕ → ℤ) :
    ∑ᶠ s : {s // (∃ τ, (square σ).label s = some ⟨2, τ⟩) ∧
      ∃ t' : SurfaceCell (square σ), SurfaceJoined (square σ) ∅ t t' ∧ s ⊆ t'.cell}, w s =
      ∑ s ∈ (({0, 1, 2} : Finset ℕ).powerset ∪ ({0, 2, 3} : Finset ℕ).powerset).erase ∅, w s := by
  let S : Set (Finset ℕ) := {s | (∃ τ, (square σ).label s = some ⟨2, τ⟩) ∧
    ∃ t' : SurfaceCell (square σ), SurfaceJoined (square σ) ∅ t t' ∧ s ⊆ t'.cell}
  have h : S = ((({0, 1, 2} : Finset ℕ).powerset ∪ ({0, 2, 3} : Finset ℕ).powerset).erase ∅ :
      Finset (Finset ℕ)) := by
    refine Set.ext fun s => ⟨fun ⟨⟨τ, hτ⟩, _⟩ => ?_, fun hs => ?_⟩
    · obtain ⟨-, h, -, r, hr, hs⟩ := label_patch_eq hτ
      refine mem_coe.2 (mem_erase.2 ⟨h.ne_empty, ?_⟩)
      simp only [mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl
      exacts [mem_union_left _ (mem_powerset.2 hs), mem_union_right _ (mem_powerset.2 hs)]
    · obtain ⟨h, hs⟩ := mem_erase.1 (mem_coe.1 hs)
      obtain ⟨n, hn⟩ : ∃ n, s ⊆ corners n :=
        (mem_union.1 hs).elim (fun h => ⟨0, mem_powerset.1 h⟩) fun h => ⟨1, mem_powerset.1 h⟩
      exact ⟨⟨σ, label_patch ⟨nonempty_iff_ne_empty.2 h, (card_le_card hn).trans
        (triangle σ n).card_eq.le, _, cell_mem_of_patch (by decide) (triangle σ n), hn⟩⟩,
          triangle σ n, surfaceJoined_square σ _ _, hn⟩
  refine (finsum_set_coe_eq_finsum_mem (f := w) S).trans ?_
  rw [h, finsum_mem_coe_finset]

/-- For matrices the basis vectors do not take the place of those of the copairing. -/
theorem exists_coord_contract_ne : ∃ x, ∃ i : Fin (matrixSurface 2 1).rank,
    (matrixSurface 2 1).coord i (contract (matrixSurface 2 1) (matrixSurface 2 1).vec x) ≠
      (matrixSurface 2 1).coord i x := by
  by_contra! h
  let A := matrixSurface 2 1
  let x : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; -1, 0]
  let f : A.carrier →ₗ[ℚ] ℚ := A.frobenius.counit ∘ₗ LinearMap.mulLeft ℚ (show A.carrier from x)
  have h₁ : f x = ∑ i : Fin A.rank, f (A.vec i) * f (A.vec i) := by
    have hx : contract A A.vec x = x := (A.sum_coord_smul_vec _).symm.trans ((sum_congr rfl
      fun i hi => congrArg (· • A.vec i) (h x ⟨i, mem_range.1 hi⟩)).trans (A.sum_coord_smul_vec x))
    conv_lhs => rw [← hx]
    exact (map_sum f _ _).trans (sum_congr rfl fun i _ => map_smul f _ _)
  have h₂ : f x = -4 := by
    refine (congrArg A.frobenius.counit ((one_mul _).symm.trans (congrArg (· * _)
      (pow_zero (A.euler : A.carrier)).symm))).trans
        ((counit_euler_pow_matrixSurface 2 1 0 (x * x)).trans ?_)
    norm_num [x, Matrix.trace_fin_two, Matrix.mul_fin_two]
  have h₃ := sum_nonneg fun (i : Fin A.rank) (_ : i ∈ univ) => mul_self_nonneg (f (A.vec i))
  linarith

end Square

end FurtherTheory.EulerExamples
