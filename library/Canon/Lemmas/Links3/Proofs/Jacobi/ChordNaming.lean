import Canon.Lemmas.Jacobi.Universality.ChordDiagram
import Canon.Lemmas.Jacobi.Universality.Series
import Canon.Vassiliev.KnotChordDiagram

/-!
# The chord diagram of a singular knot by namings of legs

Let `D` be a graph of `n` chords whose `2 n` legs stand on a circle in their order, and let `K` be a
singular knot with `n` double points. `Jacobi.Universality.IsMatching D φ` says that the naming `φ`
of the legs by the branches of the double points lets each chord join the two branches of one double
point, and `Jacobi.Universality.IsNaming` asks moreover that the parameters of the branches follow
one another along the circle. A naming of the second kind exists exactly when the chord diagram of
`D` is the official chord diagram of `K`.

## Main definitions and results

* `chordDiagram`: the chord diagram of a graph of chords with named legs.
* `exists_isMatching_iff`, `exists_isNaming_iff`: the comparison with `K.knotChordDiagram`.
* `circleDegree_eq`: the parts by degree of the diagrams on a circle.
-/

open scoped Manifold
open Jacobi Jacobi.Universality

noncomputable section

namespace Published3.Links.ChordNaming

variable {n : ℕ}

/-- The chord diagram whose legs stand at the places `0, 1, …, 2 n - 1` of a circle, a chord
joining the two legs named by the same number. -/
def chordDiagram (ψ : Fin (2 * n) ≃ Fin n × Bool) : ChordDiagram.OnCircles 1 :=
  ChordDiagram.ofEndpoints fun j b => (0, ((ψ.symm (j, b) : ℕ) : ℝ))

/-- The word of `chordDiagram`. -/
theorem endpointWords_chordDiagram (ψ : Fin (2 * n) ≃ Fin n × Bool) (c : Fin 1) :
    ChordDiagram.endpointWords (fun j b => ((0 : Fin 1), ((ψ.symm (j, b) : ℕ) : ℝ))) c =
      (List.finRange (2 * n)).map fun l => ((ψ l).1 : ℕ) := by
  rw [ChordDiagram.endpointWords_eq_map_of_pairwise_lt _ c (l := (List.finRange (2 * n)).map ψ)
    (fun x => iff_of_true (List.mem_map.2 ⟨ψ.symm x, List.mem_finRange _, ψ.apply_symm_apply x⟩)
      (Subsingleton.elim _ _)) (List.pairwise_map.2 ?_), List.map_map]
  · rfl
  · simpa using List.pairwise_lt_finRange (2 * n)

/-- The legs of a graph of chords can be named by the two branches of `n` double points. -/
theorem exists_isMatching (D : Diagram (Fin 0) (Fin (2 * n))) : ∃ ψ, IsMatching D ψ := by
  have h0 : ∀ l, ∃ m, D.pair (Sum.inr l) = Sum.inr m := fun l => by
    rcases h : D.pair (Sum.inr l) with x | m
    · exact x.1.elim0
    · exact ⟨m, rfl⟩
  choose τ hτ using h0
  have hττ : ∀ l, τ (τ l) = l := fun l => by
    have h := D.pair_pair (Sum.inr l)
    rw [hτ, hτ] at h
    exact Sum.inr_injective h
  have hne : ∀ l, τ l ≠ l := fun l h => D.pair_ne (Sum.inr l) (by rw [hτ, h])
  let e : Fin (2 * n) ≃ {l // l < τ l} × Bool :=
    { toFun := fun l => if h : l < τ l then (⟨l, h⟩, false) else
        (⟨τ l, by rw [hττ]; exact lt_of_le_of_ne (not_lt.1 h) (hne l)⟩, true)
      invFun := fun x => if x.2 then τ x.1 else x.1
      left_inv := fun l => by
        dsimp only
        split_ifs with h <;> simp_all
      right_inv := by
        rintro ⟨⟨l, hl⟩, b⟩
        cases b
        · simp [hl]
        · simp [hττ, hl.not_gt] }
  have hc : Fintype.card {l // l < τ l} = n := by
    have := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
    omega
  refine ⟨e.trans ((Fintype.equivFinOfCardEq hc).prodCongr (Equiv.refl Bool)), fun l => ?_⟩
  rw [hτ]
  congr 1
  rw [Equiv.eq_symm_apply]
  rcases lt_or_gt_of_ne (hne l) with h | h
  · simp [e, hττ, h, h.not_gt]
  · simp [e, hττ, h, h.not_gt]

/-- A list in which each leg stands once is the image of the list of all legs. -/
theorem exists_map_finRange {N : ℕ} {M : List (Fin N)} (h : M.Perm (List.finRange N)) :
    ∃ σ : Fin N ≃ Fin N, M = (List.finRange N).map σ := by
  have hl : M.length = N := by simpa using h.length_eq
  have hnd : M.Nodup := h.nodup_iff.2 (List.nodup_finRange N)
  refine ⟨Equiv.ofBijective (fun i => M.get (i.cast hl.symm))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j e => ?_, rfl⟩), ?_⟩
  · have := (hnd.get_inj_iff).1 e
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp

/-- Two namings that match the chords of one graph name the same pairs of legs. -/
theorem fst_apply_symm {D : Diagram (Fin 0) (Fin (2 * n))} {ψ φ : Fin (2 * n) ≃ Fin n × Bool}
    (hψ : IsMatching D ψ) (hφ : IsMatching D φ) (l : Fin (2 * n)) (b : Bool) :
    (φ (ψ.symm ((ψ l).1, b))).1 = (φ l).1 := by
  have h : ψ.symm ((ψ l).1, !(ψ l).2) = φ.symm ((φ l).1, !(φ l).2) :=
    Sum.inr_injective ((hψ l).symm.trans (hφ l))
  rcases Bool.eq_or_eq_not b (ψ l).2 with hb | hb
  · rw [hb, Prod.mk.eta, Equiv.symm_apply_apply]
  · rw [hb, h, Equiv.apply_symm_apply]

/-- **The chord diagram of a singular knot.** Let the chords of `D` be named by `ψ`. The legs of `D`
can be named by the branches of the double points of `K`, with each chord joining the two branches
of one double point and with the parameters of the branches in their cyclic order, exactly when the
chord diagram of `D` is the official chord diagram of `K`. -/
theorem exists_isMatching_iff {D : Diagram (Fin 0) (Fin (2 * n))} {ψ : Fin (2 * n) ≃ Fin n × Bool}
    (hψ : IsMatching D ψ) (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 n) :
    (∃ φ, IsMatching D φ ∧ IsCyclic fun l => branchParam K (φ l).1 (φ l).2) ↔
      chordDiagram ψ = K.knotChordDiagram.1 := by
  set e : Fin n → Bool → Fin 1 × ℝ := fun j b => (0, branchParam K j b) with he
  have hK : K.knotChordDiagram.1 =
      ChordDiagram.OnCircles.mk _ (ChordDiagram.isCode_endpointWords e) := rfl
  have hword := endpointWords_chordDiagram ψ
  rw [hK, chordDiagram, ChordDiagram.ofEndpoints, eq_comm, ChordDiagram.OnCircles.mk_eq_mk_iff]
  have hflat : ∀ a, a ∈ ChordDiagram.flat (ChordDiagram.endpointWords fun j b =>
      ((0 : Fin 1), ((ψ.symm (j, b) : ℕ) : ℝ))) → ∃ l, ((ψ l).1 : ℕ) = a := fun a ha => by
    obtain ⟨c, hc⟩ := ChordDiagram.mem_flat.1 ha
    rw [hword] at hc
    obtain ⟨l, -, hl⟩ := List.mem_map.1 hc
    exact ⟨l, hl⟩
  constructor
  · rintro ⟨φ, hφ, R, hR, hinc⟩
    obtain ⟨r, rfl⟩ := hR.symm
    have hwK : ∀ c, ChordDiagram.endpointWords e c =
        ((List.finRange (2 * n)).rotate r).map fun l => ((φ l).1 : ℕ) := fun c => by
      rw [ChordDiagram.endpointWords_eq_map_of_pairwise_lt e c
        (l := ((List.finRange (2 * n)).rotate r).map φ)
        (fun x => iff_of_true (List.mem_map.2 ⟨φ.symm x, List.mem_rotate.2 (List.mem_finRange _),
          φ.apply_symm_apply x⟩) (Subsingleton.elim _ _)) (List.pairwise_map.2 hinc), List.map_map]
      rfl
    let f : ℕ → ℕ := fun a => if h : a < n then ((φ (ψ.symm (⟨a, h⟩, false))).1 : ℕ) else 0
    have hf : ∀ l, f (ψ l).1 = (φ l).1 := fun l => by
      simp only [f, (ψ l).1.2, dif_pos, Fin.eta]
      rw [fst_apply_symm hψ hφ]
    refine ⟨fun _ => r, f, fun a ha b hb hab => ?_, fun c => ?_⟩
    · obtain ⟨l, rfl⟩ := hflat a ha
      obtain ⟨m, rfl⟩ := hflat b hb
      rw [hf, hf] at hab
      have h1 := fst_apply_symm hφ hψ l (φ m).2
      rw [Fin.ext hab, Prod.mk.eta, Equiv.symm_apply_apply] at h1
      rw [h1]
    · rw [hwK, hword, ← List.map_rotate, List.map_map]
      exact List.map_congr_left fun l _ => (hf l).symm
  · rintro ⟨r, f, -, h⟩
    obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin (2 * n) ≃ Fin n × Bool,
        StrictMono fun i => branchParam K (e₀ i).1 (e₀ i).2 := by
      obtain ⟨e₁⟩ := (Fintype.card_eq (α := Fin (2 * n)) (β := Fin n × Bool)).1 (by simp [mul_comm])
      let Q : Fin (2 * n) → ℝ := fun i => branchParam K (e₁ i).1 (e₁ i).2
      exact ⟨(Tuple.sort Q).trans e₁, (Tuple.monotone_sort Q).strictMono_of_injective
        ((branchParam_injective K).comp (e₁.injective.comp (Tuple.sort Q).injective))⟩
    obtain ⟨σ, hσ⟩ := exists_map_finRange (List.rotate_perm (List.finRange (2 * n)) (r 0))
    have h1 := h 0
    rw [ChordDiagram.endpointWords_eq_map_of_pairwise_lt e 0 (l := (List.finRange (2 * n)).map e₀)
      (fun x => iff_of_true (List.mem_map.2 ⟨e₀.symm x, List.mem_finRange _,
        e₀.apply_symm_apply x⟩) (Subsingleton.elim _ _))
      (List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun hij => he₀ hij)), hword,
      ← List.map_rotate, hσ, List.map_map, List.map_map, List.map_map, List.map_inj_left] at h1
    have h2 : ∀ i, ((e₀ i).1 : ℕ) = f (ψ (σ i)).1 := fun i => h1 i (List.mem_finRange i)
    have h3 : ∀ l, ((e₀ (σ.symm l)).1 : ℕ) = f (ψ l).1 := fun l => by
      rw [h2, Equiv.apply_symm_apply]
    refine ⟨σ.symm.trans e₀, fun l => ?_, (List.finRange (2 * n)).rotate (r 0),
      List.IsRotated.symm ⟨r 0, rfl⟩, ?_⟩
    · rw [hψ l]
      congr 1
      set m := ψ.symm ((ψ l).1, !(ψ l).2) with hm
      rw [Equiv.eq_symm_apply]
      have hml : m ≠ l := fun h => by
        have := congrArg (fun x => (ψ x).2) h
        simp [hm] at this
      have hfst : ((σ.symm.trans e₀) m).1 = ((σ.symm.trans e₀) l).1 := Fin.ext (by
        rw [Equiv.trans_apply, Equiv.trans_apply, h3, h3, hm, Equiv.apply_symm_apply])
      refine Prod.ext hfst (Bool.eq_not_of_ne fun h => hml ?_)
      exact (σ.symm.trans e₀).injective (Prod.ext hfst h)
    · rw [hσ, List.pairwise_map]
      refine (List.pairwise_lt_finRange _).imp fun hij => ?_
      simpa using he₀ hij

/-- The same comparison for `IsNaming`, which joins the two conditions in one. -/
theorem exists_isNaming_iff {D : Diagram (Fin 0) (Fin (2 * n))} {ψ : Fin (2 * n) ≃ Fin n × Bool}
    (hψ : IsMatching D ψ) (K : Knot.MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 n) :
    (∃ φ, IsNaming (branchParam K) D φ) ↔ chordDiagram ψ = K.knotChordDiagram.1 :=
  exists_isMatching_iff hψ K

/-- **The parts by degree.** The parts of the space of diagrams on a circle are the official ones.
-/
theorem circleDegree_eq :
    circleDegree = TangleSpace.degreePart ℝ (fun _ : Unit => SiteKind.circle) := rfl

end Published3.Links.ChordNaming
