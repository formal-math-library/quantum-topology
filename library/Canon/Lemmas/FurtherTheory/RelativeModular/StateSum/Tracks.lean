/-
Path cocycles along maps of the space and along homotopies.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Admissible
import Canon.SpineCalculus.HMoves
import Mathlib.Topology.Homotopy.Basic

/-!
# Cocycles along maps and homotopies

Along a homotopy from `f₀` to `f₁` the two pullbacks of a cocycle differ by the coboundary of its
values on the tracks of the points; so a map homotopic to the identity keeps the class. A
crushing ends at such a map that carries tetrahedra affinely onto tetrahedra, and there the
pulled back cocycle gives the values of the original one.

## Main results

* `SpineCalculus.PathCocycle.comap_eq_gauge_of_homotopy`: the tracks of a homotopy.
* `SpineCalculus.cocycleColouring_comap_value`: values on a tetrahedron carried affinely.
* `SpineCalculus.exists_map_of_crushesTo`: the map at the end of a crushing.
* `SpineCalculus.exists_gauge_isAdmissible_comap`: one cocycle admissible on both sides of a map.
-/

open QuantumHyperbolic (corner edgePath)
open TuraevViro RelativeModular
open scoped unitInterval

namespace SpineCalculus

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {G : Type*} [AddCommGroup G]

namespace PathCocycle

variable (ψ : PathCocycle M G)

/-- The two ways round the square swept by a path under a homotopy have the same value. -/
theorem apply_square {f₀ f₁ : C(M', M)} (F : f₀.Homotopy f₁) {x y : M'} (γ : Path x y) :
    ψ.toFun (γ.map f₀.continuous) + ψ.toFun (F.evalAt y) =
      ψ.toFun (F.evalAt x) + ψ.toFun (γ.map f₁.continuous) := by
  have hQ : Continuous fun p : I × I => F (p.1, γ p.2) := by fun_prop
  let ω : PathCocycle (I × I) G := ψ.comap ⟨_, hQ⟩
  have hs : SimplyConnectedSpace (I × I) := by
    have : ContractibleSpace (Set.Icc (0 : ℝ) 1) :=
      (convex_Icc 0 1).contractibleSpace (Set.nonempty_Icc.2 zero_le_one)
    infer_instance
  -- the four sides of the square
  let u : Path (0 : I) 1 := ⟨⟨id, continuous_id⟩, rfl, rfl⟩
  let bottom : Path ((0, 0) : I × I) (0, 1) := (Path.refl 0).prod u
  let top : Path ((1, 0) : I × I) (1, 1) := (Path.refl 1).prod u
  let right : Path ((0, 1) : I × I) (1, 1) := u.prod (Path.refl 1)
  let left : Path ((0, 0) : I × I) (1, 0) := u.prod (Path.refl 0)
  have h := ω.homotopic (SimplyConnectedSpace.paths_homotopic (bottom.trans right) (left.trans top))
  rw [ω.trans, ω.trans] at h
  simp only [ω, comap_toFun] at h
  convert h using 2 <;> refine ψ.apply_congr _ _ fun t => ?_ <;>
    simp [bottom, top, left, right, u, ContinuousMap.Homotopy.evalAt]

/-- Along a homotopy the pullbacks differ by the coboundary of the values on the tracks. -/
theorem comap_eq_gauge_of_homotopy {f₀ f₁ : C(M', M)} (F : f₀.Homotopy f₁) :
    ψ.comap f₁ = (ψ.comap f₀).gauge fun x => ψ.toFun (F.evalAt x) := by
  ext x y γ
  have h := ψ.apply_square F γ
  simp only [gauge_toFun, comap_toFun]
  linear_combination (norm := abel) -h

/-- Pulling back along the identity changes nothing. -/
@[simp]
theorem comap_id : ψ.comap (ContinuousMap.id M) = ψ := by
  ext x y γ
  rfl

/-- Pullback of a changed cocycle. -/
theorem comap_gauge (c : M → G) (f : C(M', M)) :
    (ψ.gauge c).comap f = (ψ.comap f).gauge (c ∘ f) :=
  rfl

/-- A map homotopic to the identity pulls a cocycle back to one of the same class. -/
theorem toClass_comap_of_homotopic {f : C(M, M)} (h : (ContinuousMap.id M).Homotopic f) :
    (ψ.comap f).toClass = ψ.toClass := by
  obtain ⟨F⟩ := h
  rw [ψ.comap_eq_gauge_of_homotopy F, toClass_gauge, comap_id]

end PathCocycle

variable {L : Set M} {L' : Set M'} {H : HTriangulation M L} {H' : HTriangulation M' L'}

/-- Where a map carries an edge of a tetrahedron affinely onto an edge, the pulled back cocycle
has the value of the original one. -/
theorem cocycleColouring_comap_value (f : C(M', M)) (ψ : PathCocycle M G) {t' : H'.tri.Tet}
    {t : H.tri.Tet} {ρ : Equiv.Perm (Fin 4)} {a b : Fin 4}
    (h : ∀ (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal t')),
      (∀ i, i ≠ a → i ≠ b → (p : Fin 4 → ℝ) i = 0) →
        (∀ i, (p' : Fin 4 → ℝ) (ρ i) = (p : Fin 4 → ℝ) i) →
          f (H'.tri.tetrahedronMap t' p') = H.tri.tetrahedronMap t p) :
    (cocycleColouring H' (ψ.comap f)).value t' (ρ a) (ρ b) =
      (cocycleColouring H ψ).value t a b := by
  refine ψ.apply_congr _ _ fun s => h (segmentPoint H.quasiRegular.1 t a b s)
    (segmentPoint H'.quasiRegular.1 t' (ρ a) (ρ b) s) (fun i hia hib => ?_) fun i => ?_
  · simp [segmentPoint, hia, hib]
  · simp [segmentPoint, Pi.single_apply]

/-- Where a map carries a vertex onto a vertex. -/
theorem apply_corner (f : C(M', M)) {t' : H'.tri.Tet} {t : H.tri.Tet}
    {ρ : Equiv.Perm (Fin 4)} {a : Fin 4}
    (h : ∀ (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (H'.tri.ideal t')),
      (∀ i, i ≠ a → (p : Fin 4 → ℝ) i = 0) →
        (∀ i, (p' : Fin 4 → ℝ) (ρ i) = (p : Fin 4 → ℝ) i) →
          f (H'.tri.tetrahedronMap t' p') = H.tri.tetrahedronMap t p) :
    f (corner H'.tri H'.quasiRegular.1 t' (ρ a)) =
      corner H.tri H.quasiRegular.1 t a :=
  h ⟨Pi.single a 1, single_mem_stdSimplex ℝ a, fun c hc => absurd hc (H.quasiRegular.1 t c)⟩
    ⟨Pi.single (ρ a) 1, single_mem_stdSimplex ℝ _, fun c hc => absurd hc (H'.quasiRegular.1 t' c)⟩
    (fun i hi => by simp [hi]) fun i => by simp [Pi.single_apply]

section Steps

variable {L₂ : Set M} {H₂ : HTriangulation M L₂}

/-- The end of a crushing: a map homotopic to the identity that carries the kept tetrahedra onto
those of the smaller triangulation, so that pulled back cocycles keep their values. -/
theorem exists_map_of_crushesTo {keep : H.tri.Tet → H₂.tri.Tet}
    (h : CrushesTo H₂.tri H.tri keep) :
    ∃ f : C(M, M), (ContinuousMap.id M).Homotopic f ∧
      (∀ t a, f (corner H₂.tri H₂.quasiRegular.1 (keep t) a) =
        corner H.tri H.quasiRegular.1 t a) ∧
      ∀ (ψ : PathCocycle M G) t a b, (cocycleColouring H₂ (ψ.comap f)).value (keep t) a b =
        (cocycleColouring H ψ).value t a b := by
  obtain ⟨F, hF0, -, hmap⟩ := h
  let f : C(M, M) := ⟨fun x => F (1, x), by fun_prop⟩
  have hkeep : ∀ t (p : TuraevViro.truncatedTetrahedron (H.tri.ideal t))
      (p' : TuraevViro.truncatedTetrahedron (H₂.tri.ideal (keep t))),
      (∀ i, (p' : Fin 4 → ℝ) ((1 : Equiv.Perm (Fin 4)) i) =
      (p : Fin 4 → ℝ) i) → f (H₂.tri.tetrahedronMap (keep t) p') = H.tri.tetrahedronMap t p :=
    fun t p p' hp => hmap t p p' (funext hp)
  exact ⟨f, ⟨⟨F, hF0, fun x => rfl⟩⟩,
    fun t a => apply_corner f (ρ := 1) (a := a) fun p p' _ hp => hkeep t p p' hp,
    fun ψ t a b => cocycleColouring_comap_value f ψ (ρ := 1) (a := a) (b := b)
      fun p p' _ hp => hkeep t p p' hp⟩

end Steps

section TwoThree

variable {L₂ : Set M} {H₂ : HTriangulation M L₂}

/-- A 2–3 H-move keeps the values of a cocycle on the edges of the outer sides. -/
theorem cocycleColouring_value_outer (m : TwoThreeHMove H H₂) (ψ : PathCocycle M G)
    {x : H.tri.Tet × Fin 4} {x' : H₂.tri.Tet × Fin 4} {φ : Equiv.Perm (Fin 4)}
    (hx : GluedTetrahedra.SidesCorrespond m.oldTet m.newTet m.keep m.oldOrder m.newOrder x x' φ)
    {a b : Fin 4} (ha : a ≠ x.2) (hb : b ≠ x.2) :
    (cocycleColouring H₂ ψ).value x'.1 (φ a) (φ b) = (cocycleColouring H ψ).value x.1 a b := by
  simpa using cocycleColouring_comap_value (H := H) (H' := H₂) (ContinuousMap.id M) ψ
    (t := x.1) (t' := x'.1) (ρ := φ) (a := a) (b := b)
    fun p p' h0 hp => m.map_outer x x' φ hx p p' (h0 x.2 ha.symm hb.symm) hp

end TwoThree

open Classical in
/-- For a map `f` to the space of `H`, a cocycle can be changed so that it colours `H` admissibly
and that its pullback, changed at a set `W` of points, colours `H'` admissibly, provided `f`
separates the ends of the edges of `H'` outside `W`. -/
theorem exists_gauge_isAdmissible_comap {X : Set G} (hX : IsSmallSymmetric X) (f : C(M', M))
    (W : Set M') (hne : ∀ t a b, a ≠ b → corner H'.tri H'.quasiRegular.1 t a ∉ W →
      corner H'.tri H'.quasiRegular.1 t b ∉ W →
        f (corner H'.tri H'.quasiRegular.1 t a) ≠
          f (corner H'.tri H'.quasiRegular.1 t b))
    (ψ : PathCocycle M G) :
    ∃ (c : M → G) (c' : M' → G), (∀ x ∉ W, c' x = 0) ∧
      (cocycleColouring H (ψ.gauge c)).IsAdmissible X ∧
      (cocycleColouring H' (((ψ.gauge c).comap f).gauge c')).IsAdmissible X := by
  let π : M' → M ⊕ M' := fun x => if x ∈ W then .inr x else .inl (f x)
  obtain ⟨c, hc⟩ := exists_potential_forall_notMem hX
    (E := (H.tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}) ⊕
      (H'.tri.Tet × {p : Fin 4 × Fin 4 // p.1 ≠ p.2}))
    (Sum.elim (fun e => .inl (corner H.tri H.quasiRegular.1 e.1 e.2.1.1))
      fun e => π (corner H'.tri H'.quasiRegular.1 e.1 e.2.1.1))
    (Sum.elim (fun e => .inl (corner H.tri H.quasiRegular.1 e.1 e.2.1.2))
      fun e => π (corner H'.tri H'.quasiRegular.1 e.1 e.2.1.2))
    (Sum.elim (fun e => (cocycleColouring H ψ).value e.1 e.2.1.1 e.2.1.2)
      fun e => (cocycleColouring H' (ψ.comap f)).value e.1 e.2.1.1 e.2.1.2)
    (by
      rintro (e | e)
      · exact Sum.inl_injective.ne ((cornerPoint_injective H.quasiRegular _).ne e.2.2)
      · simp only [Sum.elim_inr, π]
        split_ifs with ha hb hb
        · exact Sum.inr_injective.ne ((cornerPoint_injective H'.quasiRegular _).ne e.2.2)
        · exact Sum.inr_ne_inl
        · exact Sum.inl_ne_inr
        · exact Sum.inl_injective.ne (hne _ _ _ e.2.2 ha hb))
  refine ⟨c ∘ .inl, fun x => if x ∈ W then c (.inr x) - c (.inl (f x)) else 0,
    fun x hx => if_neg hx, fun t a b hab => hc (.inl (t, ⟨(a, b), hab⟩)), fun t a b hab => ?_⟩
  have h := hc (.inr (t, ⟨(a, b), hab⟩))
  have hπ : ∀ x, c (π x) = c (.inl (f x)) + if x ∈ W then c (.inr x) - c (.inl (f x)) else 0 :=
    fun x => by simp only [π]; split_ifs <;> simp
  simp only [Sum.elim_inr, hπ] at h
  rw [PathCocycle.comap_gauge, PathCocycle.gauge_gauge, cocycleColouring_gauge_value]
  simpa only [Pi.add_apply, Function.comp_apply] using h

end SpineCalculus
