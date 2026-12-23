import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Mathlib.Topology.Path
import Mathlib.Topology.CompactOpen

/-!
# The stages of the spectrification of an inclusion prespectrum

Let `X` be a spectrum of Hausdorff spaces whose adjoint structure maps `X_n → Ω X_{n+1}` are
closed embeddings.  The `k`-th stage at level `n` is the iterated loop space `Ω^k X_{n+k}`; each
stage is embedded as a closed subspace in the next one.  This file forms the union `Colim n` of
the stages at level `n` as a set, with the map `adjFun` that reads a point of `Colim n` as a
function from the interval to `Colim (n + 1)`.
-/

noncomputable section

universe u

open scoped unitInterval Topology
open Topology

namespace FoundationalLemmas.StrictSpectrum

/-- A Hausdorff space with a base point. -/
structure Based : Type (u + 1) where
  /-- The space. -/
  carrier : Type u
  /-- Its topology. -/
  [top : TopologicalSpace carrier]
  /-- It is Hausdorff. -/
  [t2 : T2Space carrier]
  /-- The base point. -/
  base : carrier

/-- The topology of a based space. -/
instance Based.instTopologicalSpace (B : Based.{u}) : TopologicalSpace B.carrier := B.top

/-- A based space is Hausdorff. -/
instance Based.instT2Space (B : Based.{u}) : T2Space B.carrier := B.t2

/-- The loops at the base point, read as maps from the interval, are a closed embedded subspace. -/
theorem isClosedEmbedding_toContinuousMap {Y : Type u} [TopologicalSpace Y] [T1Space Y] (y : Y) :
    IsClosedEmbedding fun γ : Path y y => (γ : C(I, Y)) := by
  refine ⟨⟨⟨rfl⟩, fun γ δ h => Path.ext (congrArg (fun f : C(I, Y) => (f : I → Y)) h)⟩, ?_⟩
  have hr : Set.range (fun γ : Path y y => (γ : C(I, Y))) = {f : C(I, Y) | f 0 = y ∧ f 1 = y} := by
    ext f
    refine ⟨?_, fun h => ⟨⟨f, h.1, h.2⟩, rfl⟩⟩
    rintro ⟨γ, rfl⟩
    exact ⟨γ.source, γ.target⟩
  rw [hr]
  exact (isClosed_singleton.preimage (continuous_eval_const 0)).inter
    (isClosed_singleton.preimage (continuous_eval_const 1))

/-- Composition with a closed embedding is a closed embedding of spaces of maps. -/
theorem isClosedEmbedding_postcomp {K : Type*} [TopologicalSpace K] {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (f.comp : C(K, A) → C(K, B)) := by
  refine ⟨ContinuousMap.isEmbedding_postcomp f hf.isEmbedding, ?_⟩
  have hr : Set.range (f.comp : C(K, A) → C(K, B)) =
      ⋂ t : K, {g : C(K, B) | g t ∈ Set.range f} := by
    ext g
    simp only [Set.mem_range, Set.mem_iInter]
    constructor
    · rintro ⟨g, rfl⟩ t
      exact ⟨g t, rfl⟩
    · intro h
      choose l hl using h
      exact ⟨⟨l, hf.isEmbedding.continuous_iff.2 (by simpa [Function.comp_def, hl]
        using g.continuous)⟩, ContinuousMap.ext hl⟩
  rw [hr]
  exact isClosed_iInter fun t => hf.isClosed_range.preimage (continuous_eval_const t)

/-- The loop space of a based Hausdorff space, based at the constant loop. -/
def Based.loops (B : Based.{u}) : Based.{u} :=
  haveI : T2Space (Path B.base B.base) :=
    (isClosedEmbedding_toContinuousMap B.base).isEmbedding.t2Space
  ⟨Path B.base B.base, Path.refl B.base⟩

/-- A based closed embedding. -/
abbrev Emb (A B : Based.{u}) : Type u :=
  {f : C(A.carrier, B.carrier) // IsClosedEmbedding f ∧ f A.base = B.base}

/-- The map of loop spaces of a based map. -/
def loopsMap {A B : Based.{u}} (f : C(A.carrier, B.carrier)) (hf : f A.base = B.base)
    (γ : Path A.base A.base) : Path B.base B.base :=
  ⟨f.comp γ.toContinuousMap, (congrArg f γ.source).trans hf, (congrArg f γ.target).trans hf⟩

/-- The map of loop spaces of a based closed embedding is a based closed embedding. -/
def Emb.loops {A B : Based.{u}} (f : Emb A B) : Emb A.loops B.loops :=
  have h : IsClosedEmbedding (loopsMap f.1 f.2.2) :=
    IsClosedEmbedding.of_comp_iff (isClosedEmbedding_toContinuousMap B.base) |>.1
      ((isClosedEmbedding_postcomp f.1 f.2.1).comp (isClosedEmbedding_toContinuousMap A.base))
  ⟨⟨loopsMap f.1 f.2.2, h.continuous⟩, h, Path.ext (funext fun _ => f.2.2)⟩

/-- The data from which the spectrification is built: a spectrum of Hausdorff spaces whose
adjoint structure maps are closed embeddings. -/
structure InclusionPrespectrum : Type (u + 1) where
  /-- The spaces. -/
  level : ℕ → Based.{u}
  /-- The adjoint structure maps. -/
  adj : ∀ n, Emb (level n) (level (n + 1)).loops

variable (X : InclusionPrespectrum.{u})

/-- The stage `Ω^k X_{n+k}`. -/
def stage : ℕ → ℕ → Based.{u}
  | 0, n => X.level n
  | k + 1, n => (stage k (n + 1)).loops

/-- A loop at stage `k + 1` as a path at stage `k` of the next level. -/
def toPath {k n : ℕ} (γ : (stage X (k + 1) n).carrier) :
    Path (stage X k (n + 1)).base (stage X k (n + 1)).base :=
  γ

/-- The embedding of a stage in the next stage. -/
def incl : ∀ k n, Emb (stage X k n) (stage X (k + 1) n)
  | 0, n => X.adj n
  | k + 1, n => (incl k (n + 1)).loops

/-- The embedding of a stage in a later one. -/
def tr {k l : ℕ} (h : k ≤ l) (n : ℕ) (x : (stage X k n).carrier) : (stage X l n).carrier :=
  Nat.leRecOn h (fun {j} (y : (stage X j n).carrier) => (incl X j n).1 y) x

/-- A stage is embedded in itself by the identity. -/
theorem tr_self {k : ℕ} (n : ℕ) (x : (stage X k n).carrier) : tr X le_rfl n x = x :=
  Nat.leRecOn_self (C := fun j => (stage X j n).carrier) x

/-- Moving one stage further composes with the embedding. -/
theorem tr_succ {k l : ℕ} (h : k ≤ l) (h' : k ≤ l + 1) (n : ℕ) (x : (stage X k n).carrier) :
    tr X h' n x = (incl X l n).1 (tr X h n x) :=
  Nat.leRecOn_succ (C := fun j => (stage X j n).carrier) h x

/-- The embeddings of stages in later ones compose. -/
theorem tr_trans {j k l : ℕ} (h : j ≤ k) (h' : k ≤ l) (n : ℕ) (x : (stage X j n).carrier) :
    tr X h' n (tr X h n x) = tr X (h.trans h') n x :=
  (Nat.leRecOn_trans (C := fun j => (stage X j n).carrier) h h' x).symm

/-- The embedding of a stage in a later one is a closed embedding that keeps the base point. -/
theorem tr_spec {k l : ℕ} (h : k ≤ l) (n : ℕ) :
    IsClosedEmbedding (tr X h n) ∧ tr X h n (stage X k n).base = (stage X l n).base := by
  induction l, h using Nat.le_induction with
  | base =>
    rw [funext (tr_self X (k := k) n)]
    exact ⟨IsClosedEmbedding.id, rfl⟩
  | succ l h ih =>
    have e : tr X (h.trans l.le_succ) n = (incl X l n).1 ∘ tr X h n :=
      funext fun x => tr_succ X h _ n x
    exact ⟨e ▸ (incl X l n).2.1.comp ih.1, (congrFun e _).trans
      ((congrArg (incl X l n).1 ih.2).trans (incl X l n).2.2)⟩

/-- A loop moved to a later stage has the moved values. -/
theorem toPath_tr {k l : ℕ} (h : k ≤ l) (n : ℕ) (γ : (stage X (k + 1) n).carrier) (θ : I) :
    toPath X (tr X (Nat.succ_le_succ h) n γ) θ = tr X h (n + 1) (toPath X γ θ) := by
  induction l, h using Nat.le_induction with
  | base => rw [tr_self, tr_self]
  | succ l h ih => rw [tr_succ X (Nat.succ_le_succ h), tr_succ X h, ← ih]; rfl

/-- Two points of stages are identified when they agree at some later stage. -/
def setoid (n : ℕ) : Setoid (Σ k, (stage X k n).carrier) where
  r p q := ∃ l, ∃ hp : p.1 ≤ l, ∃ hq : q.1 ≤ l, tr X hp n p.2 = tr X hq n q.2
  iseqv := by
    refine ⟨fun p => ⟨p.1, le_rfl, le_rfl, rfl⟩, fun ⟨l, hp, hq, h⟩ => ⟨l, hq, hp, h.symm⟩, ?_⟩
    rintro p q r ⟨l, hp, hq, h⟩ ⟨m, hq', hr, h'⟩
    refine ⟨max l m, hp.trans (le_max_left ..), hr.trans (le_max_right ..), ?_⟩
    rw [← tr_trans X hp (le_max_left l m), h, tr_trans, ← tr_trans X hq' (le_max_right l m), h',
      tr_trans]

/-- The union of the stages at level `n`, as a set. -/
def Colim (n : ℕ) : Type u :=
  Quotient (setoid X n)

/-- The map of a stage into the union. -/
def ι (k n : ℕ) (x : (stage X k n).carrier) : Colim X n :=
  Quotient.mk (setoid X n) ⟨k, x⟩

/-- A point moved to a later stage is the same point of the union. -/
theorem ι_tr {k l : ℕ} (h : k ≤ l) (n : ℕ) (x : (stage X k n).carrier) :
    ι X l n (tr X h n x) = ι X k n x :=
  Quotient.sound ⟨l, le_rfl, h, tr_self X n _⟩

/-- The map of a stage into the union is compatible with the embedding in the next stage. -/
theorem ι_incl (k n : ℕ) (x : (stage X k n).carrier) :
    ι X (k + 1) n ((incl X k n).1 x) = ι X k n x := by
  conv_rhs => rw [← ι_tr X k.le_succ n x, tr_succ X le_rfl, tr_self]

/-- A stage is a subset of the union. -/
theorem ι_injective (k n : ℕ) : Function.Injective (ι X k n) := by
  intro x y h
  obtain ⟨l, hp, hq, he⟩ := Quotient.exact h
  exact (tr_spec X hp n).1.injective he

/-- Every point of the union lies in some stage. -/
theorem exists_ι {n : ℕ} (e : Colim X n) : ∃ k x, ι X k n x = e :=
  Quotient.inductionOn e fun p => ⟨p.1, p.2, rfl⟩

/-- The stages increase. -/
theorem range_ι_mono {k l : ℕ} (h : k ≤ l) (n : ℕ) : Set.range (ι X k n) ⊆ Set.range (ι X l n) :=
  Set.range_subset_iff.2 fun x => ⟨tr X h n x, ι_tr X h n x⟩

/-- A point of the union, read as a function from the interval to the union of the next level. -/
def adjFun (n : ℕ) : Colim X n → I → Colim X (n + 1) :=
  Quotient.lift (fun p θ => ι X p.1 (n + 1) (toPath X ((incl X p.1 n).1 p.2) θ)) (by
    have key : ∀ k l (h : k ≤ l) x θ, ι X l (n + 1) (toPath X ((incl X l n).1 (tr X h n x)) θ) =
        ι X k (n + 1) (toPath X ((incl X k n).1 x) θ) := by
      intro k l h x θ
      have e : (incl X l n).1 (tr X h n x) =
          tr X (Nat.succ_le_succ h) n ((incl X k n).1 x) := by
        rw [← tr_succ X h (h.trans l.le_succ)]
        conv_rhs => rw [← tr_self X n x, ← tr_succ X le_rfl k.le_succ, tr_trans]
      rw [e, toPath_tr X h, ι_tr]
    rintro p q ⟨l, hp, hq, h⟩
    funext θ
    rw [← key _ _ hp, h, key _ _ hq])

/-- The function of a point of a stage. -/
theorem adjFun_ι (k n : ℕ) (x : (stage X k n).carrier) (θ : I) :
    adjFun X n (ι X k n x) θ = ι X k (n + 1) (toPath X ((incl X k n).1 x) θ) :=
  rfl

/-- The function of a loop is the loop followed by the map of its stage into the union. -/
theorem adjFun_ι_succ (k n : ℕ) (γ : (stage X (k + 1) n).carrier) (θ : I) :
    adjFun X n (ι X (k + 1) n γ) θ = ι X k (n + 1) (toPath X γ θ) :=
  ι_incl X k (n + 1) (toPath X γ θ)

/-- A point is determined by its function. -/
theorem adjFun_injective (n : ℕ) : Function.Injective (adjFun X n) := by
  intro a b h
  obtain ⟨i, x, rfl⟩ := exists_ι X a
  obtain ⟨j, y, rfl⟩ := exists_ι X b
  rw [← ι_tr X (le_max_left i j) n x, ← ι_tr X (le_max_right i j) n y] at h ⊢
  refine congrArg _ ((incl X _ n).2.1.injective ?_)
  exact Path.ext (funext fun θ => ι_injective X _ _ (congrFun h θ))

end FoundationalLemmas.StrictSpectrum
