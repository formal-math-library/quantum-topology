import Canon.Lemmas.FoundationalLemmas.StrictSpectrum.FixedPoint
import Canon.Lemmas.StableHomotopy.Sphere

/-!
# A spectrum in the strict sense with two path components in its zeroth space

The sphere spectrum is an inclusion prespectrum: its spaces are compact and Hausdorff and the
adjoints of its structure maps are injective.  Its spectrification is a `Topology.Spectrum`, and
the two points of `S⁰` lie in different path components of its zeroth space, because the collapse
of the cube onto the sphere is not null-homotopic in any dimension.
-/

noncomputable section

universe u

open scoped unitInterval Topology
open Topology SequentialSpectrum

namespace FoundationalLemmas.StrictSpectrum

/-- The `n`-th sphere of the sphere spectrum. -/
abbrev Sph (n : ℕ) : Type u :=
  SmashSphere n (ULift.{u} Bool) ⟨false⟩

/-- The spheres of the sphere spectrum are Hausdorff, the zeroth one being discrete. -/
theorem t2Space_sph : ∀ n, T2Space (Sph.{u} n)
  | 0 =>
    haveI : DiscreteTopology (Sph.{u} 0) :=
      discreteTopology_iff_forall_isOpen.2 fun s => isOpen_coinduced.2
        (isOpen_discrete ((Quotient.mk _ : (Fin 0 → I) × ULift.{u} Bool → Sph.{u} 0) ⁻¹' s))
    inferInstance
  | n + 1 => SmashSphere.t2Space_bool n.succ_pos

/-- The spheres of the sphere spectrum are compact. -/
theorem compactSpace_sph (n : ℕ) : CompactSpace (Sph.{u} n) :=
  inferInstanceAs (CompactSpace (Quotient (smashSphereSetoid n (ULift.{u} Bool) ⟨false⟩)))

/-- The `n`-th space of the sphere spectrum as a based Hausdorff space. -/
def sphereLevel (n : ℕ) : Based.{u} :=
  haveI := t2Space_sph.{u} n
  ⟨Sph.{u} n, sphereSpectrum.{u}.base n⟩

/-- The loop `t ↦ s (t, x)` of a point of a sphere. -/
def sphereAdj (n : ℕ) (x : sphereSpectrum.{u}.space n) :
    Path (sphereSpectrum.{u}.base (n + 1)) (sphereSpectrum.{u}.base (n + 1)) :=
  ⟨⟨fun t => sphereSpectrum.{u}.structMap n (t, x), by fun_prop⟩,
    sphereSpectrum.structMap_zero n x, sphereSpectrum.structMap_one n x⟩

/-- Two points of a sphere with the same loop in the next sphere are equal. -/
theorem sphereAdj_injective (n : ℕ) : Function.Injective (sphereAdj.{u} n) := by
  intro x y h
  obtain ⟨v, z, rfl⟩ := SmashSphere.exists_mk_eq x
  obtain ⟨w, z', rfl⟩ := SmashSphere.exists_mk_eq y
  let t : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : (SmashSphere.mk (Fin.cons t v) z : Sph.{u} (n + 1)) =
      SmashSphere.mk (Fin.cons t w) z' :=
    congrArg (fun γ : Path _ _ => γ t) h
  have key : ∀ u : Fin n → I, Fin.cons t u ∈ Cube.boundary (Fin (n + 1)) →
      u ∈ Cube.boundary (Fin n) := by
    rintro u ⟨i, hi⟩
    induction i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero] at hi
      rcases hi with hi | hi <;> · have := congrArg Subtype.val hi; simp [t] at this
    | succ j => exact ⟨j, by simpa using hi⟩
  rcases SmashSphere.mk_eq_mk_iff.1 h1 with ⟨e, rfl⟩ | ⟨e, e'⟩
  · rw [show v = w from funext fun i => by simpa using congrFun e i.succ]
  · exact SmashSphere.mk_eq_mk_iff.2 (Or.inr ⟨e.imp_left (key v), e'.imp_left (key w)⟩)

/-- The sphere spectrum as an inclusion prespectrum. -/
def spherePrespectrum : InclusionPrespectrum.{u} where
  level := sphereLevel
  adj n :=
    haveI : CompactSpace (sphereLevel.{u} n).carrier := compactSpace_sph n
    haveI : T2Space (sphereLevel.{u} (n + 1)).loops.carrier := Based.t2 _
    have hc : Continuous (sphereAdj.{u} n) := continuous_induced_rng.2
      (ContinuousMap.continuous_of_continuous_uncurry _
        ((sphereSpectrum.{u}.structMap n).continuous.comp (continuous_snd.prodMk continuous_fst)))
    ⟨(⟨sphereAdj.{u} n, hc⟩ :
        C((sphereLevel.{u} n).carrier, (sphereLevel.{u} (n + 1)).loops.carrier)),
      Continuous.isClosedEmbedding (X := (sphereLevel.{u} n).carrier)
        (Y := (sphereLevel.{u} (n + 1)).loops.carrier) hc (sphereAdj_injective n),
      Path.ext (funext fun t => sphereSpectrum.structMap_base n t)⟩

/-- The level reached by evaluating a point of stage `k` of level `n` on a cube. -/
def lvl : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => lvl k (n + 1)

/-- The level reached is `n + k`. -/
theorem lvl_eq : ∀ k n, lvl k n = n + k
  | 0, _ => rfl
  | k + 1, n => by rw [lvl, lvl_eq k]; omega

/-- Evaluation of an iterated loop on a cube. -/
def ev : ∀ k n, (stage spherePrespectrum.{u} k n).carrier → (Fin k → I) → Sph.{u} (lvl k n)
  | 0, _, x, _ => x
  | k + 1, n, γ, u => ev k (n + 1) (toPath spherePrespectrum γ (u 0)) fun i => u i.succ

/-- Evaluation is continuous in the loop and the point of the cube together. -/
theorem continuous_ev : ∀ k n,
    Continuous fun p : (stage spherePrespectrum.{u} k n).carrier × (Fin k → I) => ev k n p.1 p.2
  | 0, _ => continuous_fst
  | k + 1, n => by
    have h : Continuous fun p : (stage spherePrespectrum.{u} (k + 1) n).carrier × (Fin (k + 1) → I)
        => toPath spherePrespectrum p.1 (p.2 0) :=
      ContinuousEval.continuous_eval.comp
        (f := fun p : (stage spherePrespectrum.{u} (k + 1) n).carrier × (Fin (k + 1) → I) =>
          (toPath spherePrespectrum p.1, p.2 0))
        (Continuous.prodMk continuous_fst ((continuous_apply 0).comp continuous_snd))
    exact (continuous_ev k (n + 1)).comp (h.prodMk (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_snd))

/-- The base point evaluates to the base point. -/
theorem ev_base : ∀ k n u,
    ev k n (stage spherePrespectrum.{u} k n).base u = sphereSpectrum.{u}.base (lvl k n)
  | 0, _, _ => rfl
  | k + 1, n, u => ev_base k (n + 1) fun i => u i.succ

/-- Evaluation sends the boundary of the cube to the base point. -/
theorem ev_boundary : ∀ k n γ u, u ∈ Cube.boundary (Fin k) →
    ev.{u} k n γ u = sphereSpectrum.{u}.base (lvl k n)
  | 0, _, _, _, ⟨i, _⟩ => i.elim0
  | k + 1, n, γ, u, ⟨i, hi⟩ => by
    induction i using Fin.cases with
    | zero =>
      have h : toPath spherePrespectrum γ (u 0) = (stage spherePrespectrum k (n + 1)).base := by
        rcases hi with h | h <;> rw [h]
        exacts [(toPath spherePrespectrum γ).source, (toPath spherePrespectrum γ).target]
      change ev k (n + 1) _ _ = _
      rw [h]
      exact ev_base k (n + 1) _
    | succ j => exact ev_boundary k (n + 1) _ _ ⟨j, hi⟩

/-- The point of the big cube made of the arguments of an evaluation. -/
def join : ∀ k n, (Fin k → I) → (Fin n → I) → Fin (lvl k n) → I
  | 0, _, _, v => v
  | k + 1, n, u, v => join k (n + 1) (fun i => u i.succ) (Fin.cons (u 0) v)

/-- The evaluation arguments that make up a point of the big cube. -/
def split : ∀ k n, (Fin (lvl k n) → I) → (Fin k → I) × (Fin n → I)
  | 0, _, w => (Fin.elim0, w)
  | k + 1, n, w => (Fin.cons ((split k (n + 1) w).2 0) (split k (n + 1) w).1,
      fun i => (split k (n + 1) w).2 i.succ)

/-- Joining a split point gives it back. -/
theorem join_split : ∀ k n w, join k n (split k n w).1 (split k n w).2 = w
  | 0, _, _ => rfl
  | k + 1, n, w => by
    simp only [join, split, Fin.cons_zero, Fin.cons_succ]
    refine (congrArg (join k (n + 1) (split k (n + 1) w).1) ?_).trans (join_split k (n + 1) w)
    exact Fin.cons_self_tail _

/-- Splitting is continuous. -/
theorem continuous_split : ∀ k n, Continuous (split k n)
  | 0, _ => continuous_const.prodMk continuous_id
  | k + 1, n => by
    have h := continuous_split k (n + 1)
    exact (Continuous.finCons (A := fun _ => I) ((continuous_apply 0).comp h.snd) h.fst).prodMk
      (continuous_pi fun i => (continuous_apply i.succ).comp h.snd)

/-- A boundary point splits into a pair with a boundary component. -/
theorem split_boundary : ∀ k n w, w ∈ Cube.boundary (Fin (lvl k n)) →
    (split k n w).1 ∈ Cube.boundary (Fin k) ∨ (split k n w).2 ∈ Cube.boundary (Fin n)
  | 0, _, _, h => Or.inr h
  | k + 1, n, w, h => by
    rcases split_boundary k (n + 1) w h with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Or.inl ⟨i.succ, by simpa [split] using hi⟩
    · induction i using Fin.cases with
      | zero => exact Or.inl ⟨0, by simpa [split] using hi⟩
      | succ j => exact Or.inr ⟨j, hi⟩

/-- The class `[v, z]` as a point of stage `0`. -/
def spherePoint {n : ℕ} (v : Fin n → I) (z : ULift.{u} Bool) :
    (stage spherePrespectrum.{u} 0 n).carrier :=
  (SmashSphere.mk v z : Sph.{u} n)

/-- A point of a sphere moved to stage `k` evaluates to the class of the joined point. -/
theorem ev_tr : ∀ k n (v : Fin n → I) (z : ULift.{u} Bool) (u : Fin k → I),
    ev k n (tr spherePrespectrum k.zero_le n (spherePoint v z)) u =
      SmashSphere.mk (join k n u v) z
  | 0, n, v, z, u => by rw [ev, tr_self]; rfl
  | k + 1, n, v, z, u => by
    have e : tr spherePrespectrum (k + 1).zero_le n (spherePoint v z) =
        tr spherePrespectrum (Nat.succ_le_succ k.zero_le) n
          ((incl spherePrespectrum 0 n).1 (spherePoint v z)) := by
      conv_rhs => rw [← tr_self spherePrespectrum n (spherePoint v z),
        ← tr_succ spherePrespectrum le_rfl (Nat.zero_le 1), tr_trans]
    rw [ev, e, toPath_tr spherePrespectrum k.zero_le]
    exact ev_tr k (n + 1) (Fin.cons (u 0) v) z fun i => u i.succ

/-- The point of `S⁰` other than the base point, in the zeroth space of the spectrification. -/
def zeroTrue : Colim spherePrespectrum.{u} 0 :=
  ι spherePrespectrum 0 0 (spherePoint Fin.elim0 ⟨true⟩)

/-- No path joins the two points of `S⁰` in the zeroth space of the spectrification. -/
theorem not_joined_zeroTrue :
    ¬ Joined zeroTrue.{u} (base spherePrespectrum.{u} 0) := by
  intro h
  obtain ⟨l, hl, ⟨γ⟩⟩ := exists_joined_of_joined spherePrespectrum (k := 0) h
  obtain ⟨δ⟩ : Joined (tr spherePrespectrum (l + 1).zero_le 0
      (spherePoint Fin.elim0 ⟨true⟩)) (stage spherePrespectrum (l + 1) 0).base := by
    refine ⟨(γ.map (incl spherePrespectrum l 0).1.continuous).cast ?_ ?_⟩
    · rw [← tr_succ spherePrespectrum hl]
    · rw [(tr_spec spherePrespectrum hl 0).2, (incl spherePrespectrum l 0).2.2]
  have hpos : 0 < lvl (l + 1) 0 := by rw [lvl_eq]; omega
  refine sphereLoop_not_homotopic_const.{u} hpos ⟨?_⟩
  have hsplit : ∀ w, join (l + 1) 0 (split (l + 1) 0 w).1 Fin.elim0 = w := fun w => by
    conv_rhs => rw [← join_split (l + 1) 0 w]
    rw [Subsingleton.elim (split (l + 1) 0 w).2 Fin.elim0]
  exact
    { toFun := fun p => ev (l + 1) 0 (δ p.1) (split (l + 1) 0 p.2).1
      continuous_toFun := (continuous_ev (l + 1) 0).comp
        ((δ.continuous.comp continuous_fst).prodMk
          ((continuous_split (l + 1) 0).fst.comp continuous_snd))
      map_zero_left := fun w => by
        change ev (l + 1) 0 (δ 0) _ = SmashSphere.mk w ⟨true⟩
        rw [δ.source, ev_tr, hsplit]
      map_one_left := fun w => by
        change ev (l + 1) 0 (δ 1) _ = sphereSpectrum.base _
        rw [δ.target, ev_base]
      prop' := fun t w hw => by
        have hb : (split (l + 1) 0 w).1 ∈ Cube.boundary (Fin (l + 1)) :=
          (split_boundary (l + 1) 0 w hw).resolve_right fun ⟨i, _⟩ => i.elim0
        exact (ev_boundary (l + 1) 0 (δ t) _ hb).trans ((sphereLoop _).2 w hw).symm }

/-- The spectrification of the sphere spectrum, a spectrum in the strict sense. -/
def sphereSpectrification : Topology.Spectrum.{u} :=
  spectrum spherePrespectrum

/-- There is a spectrum whose zeroth space is not path connected: it has two points that no path
joins. -/
theorem exists_spectrum_not_joined :
    ∃ E : Topology.Spectrum.{u}, ∃ x : E.space 0,
      ¬ @Joined (E.space 0) (E.topologicalSpace 0) x (E.base 0) :=
  ⟨sphereSpectrification, zeroTrue, not_joined_zeroTrue⟩

end FoundationalLemmas.StrictSpectrum
