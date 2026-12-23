import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.SchurClasses

/-!
# The Schur basis

Cut some indices off a strand of a web. The quotient stack of the new web is a bundle of
Grassmannians over that of the old one. So its classes are free over the classes below, with the
Schur classes of the partitions in a rectangle as a basis.

## Main definitions

* `WebsterWilliamson.Web.Hom.Cuts`: maps of webs that cut the strands of one edge in two.

## Main results

* `WebsterWilliamson.Web.exists_splitsOff`: some indices can be split off from their strand.
* `WebsterWilliamson.Web.Hom.Cuts.bijective_sum_schurClass`: the Schur basis.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology JacobiTrudi
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack Charts

variable {N n : ℕ}

section Flags

variable (W : Web N) (x : W.Edge) (D : Set (Fin N))

/-- The partition in which some indices are split off from their blocks. -/
def flaggedSetoid (b : Fin N → Fin N) : Setoid (Fin N) where
  r i j := i = j ∨ i ∉ D ∧ j ∉ D ∧ b i = b j
  iseqv :=
    { refl _ := .inl rfl
      symm h := h.imp Eq.symm fun h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩
      trans := by
        rintro _ _ _ (rfl | h) (rfl | h')
        exacts [.inl rfl, .inr h', .inr h, .inr ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩] }

/-- Some indices can be split off from their strand. -/
theorem exists_splitsOff : ∃ (W' : Web N) (f : W'.Hom W), f.SplitsOff x D := by
  classical
  let b (y : W.Edge) (i : Fin N) : Fin N :=
    if y = x then (Quotient.mk (flaggedSetoid D (W.edge x)) i).out else W.edge y i
  have hb (i j : Fin N) : b x i = b x j ↔ i = j ∨ i ∉ D ∧ j ∉ D ∧ W.edge x i = W.edge x j := by
    simp only [b, if_true]
    exact Quotient.out_inj.trans Quotient.eq
  have hb' (y : W.Edge) (hy : y ≠ x) : b y = W.edge y := funext fun i ↦ if_neg hy
  have hle (y : W.Edge) (i j : Fin N) (h : b y i = b y j) : W.edge y i = W.edge y j := by
    obtain rfl | hy := eq_or_ne y x
    · obtain rfl | h := (hb i j).1 h
      exacts [rfl, h.2.2]
    · rwa [hb' y hy] at h
  exact ⟨{ Vertex := W.Vertex, Edge := W.Edge, left := W.left, right := W.right
           vertex := W.vertex, edge := b
           vertex_eq_of_left := fun a i j h ↦ W.vertex_eq_of_left a i j (hle _ i j h)
           vertex_eq_of_right := fun a i j h ↦ W.vertex_eq_of_right a i j (hle _ i j h) },
    { vertex := id, edge := id, left_vertex := fun _ ↦ rfl, right_vertex := fun _ ↦ rfl
      vertex_eq := fun _ _ _ ↦ id, edge_eq := hle },
    { bijective_vertex := Function.bijective_id, bijective_edge := Function.bijective_id
      vertex_eq := fun _ _ _ ↦ id
      edge_eq := fun {y} hy i j h ↦ by
        change b y i = b y j
        rwa [hb' y hy]
      edge_eq_iff := hb }⟩

end Flags

/-- A map of webs cuts the strands of every edge into the parts inside and outside a set, if the
webs have the same vertices and the same edges. -/
structure Hom.Cuts {W W' : Web N} (f : W'.Hom W) (D : W.Edge → Set (Fin N)) : Prop where
  bijective_vertex : Function.Bijective f.vertex
  bijective_edge : Function.Bijective f.edge
  vertex_eq (a : W.Vertex) (i j : Fin N) :
    W.vertex a i = W.vertex a j → W'.vertex (f.vertex a) i = W'.vertex (f.vertex a) j
  edge_eq_iff (y : W.Edge) (i j : Fin N) : W'.edge (f.edge y) i = W'.edge (f.edge y) j ↔
    W.edge y i = W.edge y j ∧ (i ∈ D y ↔ j ∈ D y)

namespace Hom.Cuts

variable {W W' : Web N} {f : W'.Hom W} {x : W.Edge} {D : W.Edge → Set (Fin N)} (h : f.Cuts D)

section

include h

theorem isSmooth (k : Type) [CommRing k] : (f.map k).IsSmooth :=
  f.isSmooth_map k h.bijective_vertex.1 h.vertex_eq

theorem splitsOff_comp (hD : ∀ y ≠ x, D y = ∅) {V : Web N} {g : V.Hom W'}
    (hg : g.SplitsOff (f.edge x) (D x)) : (f.comp g).SplitsOff x (D x) where
  bijective_vertex := hg.bijective_vertex.comp h.bijective_vertex
  bijective_edge := hg.bijective_edge.comp h.bijective_edge
  vertex_eq a i j hij := hg.vertex_eq _ i j (h.vertex_eq a i j hij)
  edge_eq {y} hy i j hij := hg.edge_eq (h.bijective_edge.1.ne hy) i j
    ((h.edge_eq_iff y i j).2 ⟨hij, by simp [hD y hy]⟩)
  edge_eq_iff i j := by
    refine (hg.edge_eq_iff i j).trans ?_
    rw [h.edge_eq_iff]
    tauto

variable {e : Fin n ↪ Fin N} (hx : D x = Set.range e)

include hx

theorem isUnion : W'.IsUnion (f.edge x) e := fun i q hq ↦
  hx ▸ ((h.edge_eq_iff x (e i) q).1 hq).2.1 (hx ▸ Set.mem_range_self i)

theorem card_strand (hs : ∀ i j, W.edge x (e i) = W.edge x (e j)) (j : Fin n) :
    Fintype.card {q // W'.edge (f.edge x) q = W'.edge (f.edge x) (e j)} = n := by
  have hq (q : Fin N) : W'.edge (f.edge x) q = W'.edge (f.edge x) (e j) ↔ q ∈ Set.range e := by
    rw [h.edge_eq_iff, hx]
    refine ⟨fun h ↦ h.2.2 (Set.mem_range_self j), ?_⟩
    rintro ⟨i, rfl⟩
    exact ⟨hs i j, by simp⟩
  exact (Fintype.card_congr ((Equiv.subtypeEquivRight hq).trans
    (Equiv.ofInjective e e.injective).symm)).trans (Fintype.card_fin n)

end

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {e : Fin n ↪ Fin N} (hx : D x = Set.range e)

/-- **The Schur basis.** If `n` indices are cut off a strand of colour `r`, then the Schur classes
of the partitions with `n` parts up to `r - n` are a basis. -/
theorem bijective_sum_schurClass (hD : ∀ y ≠ x, D y = ∅) (hf : (f.map k).IsSmooth)
    (hs : ∀ i j, W.edge x (e i) = W.edge x (e j)) {r : ℕ} (hn : n ≤ r)
    (hr : ∀ i, Fintype.card {q // W.edge x q = W.edge x (e i)} = r)
    (Y : Sheaf (etaleTopology (W.stack k) F) (ModuleCat.{0} ℤ_[ℓ])) :
    Function.Bijective fun y : {b : Fin n → Fin (r - n + 1) // Antitone b} → Classes Y ↦
      ∑ b, Classes.product (W'.schurClass c (h.isUnion hx) (Fin.val ∘ b.1))
        (Classes.pull @hf Y (y b)) := by
  obtain ⟨V, g, hg⟩ := W'.exists_splitsOff (f.edge x) (Set.range e)
  have hgs : (g.map k).IsSmooth := hg.isSmooth
  have h' : (f.comp g).SplitsOff x (Set.range e) := hx ▸ h.splitsOff_comp hD (hx ▸ hg)
  have hfg : ((f.comp g).map k).IsSmooth := h'.isSmooth
  obtain ⟨α, hα⟩ := Classes.exists_pull_pull @hgs @hf @hfg (map_comp ..).symm Y
  let χ (j : Fin n) : Character (V.stack k) := hg.character k (Set.mem_range_self j)
  have key {l : ℕ} (b : Fin l → ℕ) (y : Classes ((inverseImage hf ℤ_[ℓ]).obj Y)) :
      Classes.pull @hgs _ (Classes.product (W'.schurClass c (h.isUnion hx) b) y) =
        c.eval χ (jtDet (completeHom X) b) (Classes.pull @hgs _ y) := by
    rw [Classes.pull_product, hg.pull_schurClass c (h.isUnion hx) @hgs,
      ← c.eval_eq_product _ (Schur.isHomogeneous_jtDet _ b)]
  refine Schur.bijective_sum_of_jtDet (p := Classes.pull @hf Y) (q := Classes.pull @hgs _)
    (c.eval χ) hn (fun m y ↦ ⟨_, (key (Function.const (Fin 1) m) y).trans ?_⟩)
    (s := fun b ↦ Classes.product (W'.schurClass c (h.isUnion hx) b)) key ?_ ?_
  · simp [jtDet, extend]
  · refine hg.bijective_sum_eval c e.injective @hgs
      (fun i j ↦ (h.edge_eq_iff ..).2 ⟨hs i j, by simp [hx]⟩) (r := fun j ↦ n - j) (fun j ↦ ?_) _
    rw [h.card_strand hx hs, Nat.sub_add_cancel j.isLt.le]
  · have h₂ := h'.bijective_sum_eval c e.injective @hfg hs (r := fun j ↦ r - j)
      (fun j ↦ (hr j).trans (Nat.sub_add_cancel (j.isLt.le.trans hn)).symm) Y
    refine (congrArg Function.Bijective (funext fun y ↦ ?_)).mpr
      ((Classes.bijective_comap α.hom).comp h₂)
    rw [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hα, c.comap_eval]
    rfl

end Hom.Cuts

end WebsterWilliamson.Web
