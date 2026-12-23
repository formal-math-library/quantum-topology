/-
Boundary classes and weights of discs for another Seifert normal field.
-/
import Canon.Lemmas.KnotContact.DiscWeight.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Boundary
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertNormal

/-!
# Changing the Seifert normal field

Two Seifert normal fields of a knot differ by a periodic angle.  So the coordinates on the unit
conormal lift for the one are those for the other, less this angle, and with the endpoint paths to
the same points the boundary arcs of every disc have the same classes.

## Main results

* `KnotContact.ConeDisc.exists_hasArcClasses_iff`: the classes and the weights of discs do not
  depend on the field.
-/

open Filter Topology

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {N N' : ℝ → Space}

/-- The endpoint paths to the same points for a normal field that is ahead by the angle `φ`. -/
def CappingCoord.turnBack {c : ReebChord K} (γ : CappingCoord K N c) {φ : ℝ → ℝ}
    (h : ∀ s θ, torusPoint K N' s θ = torusPoint K N s (θ + φ s)) : CappingCoord K N' c where
  startCoord := (γ.startCoord.1, γ.startCoord.2 - φ γ.startCoord.1)
  finishCoord := (γ.finishCoord.1, γ.finishCoord.2 - φ γ.finishCoord.1)
  torusPoint_start := by rw [h, sub_add_cancel, γ.torusPoint_start]
  torusPoint_finish := by rw [h, sub_add_cancel, γ.torusPoint_finish]

namespace ConeDisc

variable {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J)

/-- A limit of coordinates of boundary points has, up to full turns, the coordinates of their
limit. -/
theorem periodic_eq_of_tendsto (hN : IsSeifertNormal K N) {φ : ℝ → ℝ}
    (hp : Function.Periodic φ (2 * Real.pi)) {lift : ℝ → Fin 2 → ℝ}
    (hl : ∀ s : ℝ, (∀ i, s ≠ D.puncture i) → torusPoint K N (lift s 0) (lift s 1) =
      D.boundaryPoint s) {F : Filter ℝ} [F.NeBot] (hF : ∀ᶠ s in F, ∀ i, s ≠ D.puncture i)
    {a b : Fin 2 → ℝ} {x : Phase} (ha : Tendsto lift F (𝓝 a)) (hx : Tendsto D.boundaryPoint F (𝓝 x))
    (hb : torusPoint K N (b 0) (b 1) = x) : φ (b 0) = φ (a 0) := by
  have h1 : torusPoint K N (a 0) (a 1) = x := tendsto_nhds_unique
    (((hN.continuous_torusPoint.comp (f := fun v : Fin 2 → ℝ => (v 0, v 1))
      (by fun_prop)).tendsto a).comp ha)
    (hx.congr' (hF.mono fun s hs => (hl s hs).symm))
  obtain ⟨n, hn⟩ := (exists_int_torusPoint hN (hb.trans h1.symm)).2 0
  rw [show b 0 = a 0 + n * (2 * Real.pi) by linarith]
  exact hp.int_mul n (a 0)

/-- With the endpoint paths to the same points the classes are the same for a field that is ahead
by a periodic angle. -/
theorem HasArcTurns.turnBack {D : ConeDisc K J} {hN : IsSeifertNormal K N}
    (hN' : IsSeifertNormal K N')
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hp : Function.Periodic φ (2 * Real.pi))
    (h : ∀ s θ, torusPoint K N' s θ = torusPoint K N s (θ + φ s))
    {path : ∀ c, CappingCoord K N c} {A : Fin (D.arity + 1) → Fin 2 → ℤ}
    (hA : D.HasArcTurns hN path A) : D.HasArcTurns hN' (fun c => (path c).turnBack h) A := by
  obtain ⟨lift, top, bot, left, right, hl, ht, hb, hlr, hA⟩ := hA
  let T : (Fin 2 → ℝ) → Fin 2 → ℝ := fun a => ![a 0, a 1 - φ (a 0)]
  have hT : Continuous T := continuous_pi fun l => by
    fin_cases l
    · exact continuous_apply 0
    · exact (continuous_apply 1).sub (hφ.comp (continuous_apply 0))
  have hT1 : ∀ a : Fin 2 → ℝ, torusPoint K N' (T a 0) (T a 1) = torusPoint K N (a 0) (a 1) :=
    fun a => by simp [T, h]
  have hne : ∀ i, ∀ᶠ s in 𝓝[≠] D.puncture i, ∀ j, s ≠ D.puncture j := fun i =>
    eventually_all.2 fun j => by
      rcases eq_or_ne i j with rfl | hij
      · exact self_mem_nhdsWithin
      · exact mem_nhdsWithin_of_mem_nhds
          (isOpen_compl_singleton.mem_nhds (D.puncture_strictMono.injective.ne hij))
  have key := fun {F : Filter ℝ} (_ : F.NeBot) (hF : ∀ᶠ s in F, ∀ i, s ≠ D.puncture i)
      {a b : Fin 2 → ℝ} {x : Phase} => D.periodic_eq_of_tendsto hN hp (lift := lift)
        (fun s hs => (hl s hs).2) hF (a := a) (b := b) (x := x)
  refine ⟨fun s => T (lift s), T top, T bot, fun i => T (left i), fun i => T (right i),
    fun s hs => ⟨hT.continuousAt.comp (hl s hs).1, (hT1 _).trans (hl s hs).2⟩,
    (hT.tendsto _).comp ht, (hT.tendsto _).comp hb,
    fun i => ⟨(hT.tendsto _).comp (hlr i).1, (hT.tendsto _).comp (hlr i).2⟩, fun j l => ?_⟩
  have hstart : φ ((Fin.cons (path D.positive).finishAngles
      (fun i => (path (D.negative i)).startAngles) : Fin (D.arity + 1) → Fin 2 → ℝ) j 0) =
        φ ((Fin.cons bot right : Fin (D.arity + 1) → Fin 2 → ℝ) j 0) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact key atBot_neBot (eventually_all.2 fun i => eventually_ne_atBot _) hb
        D.tendsto_boundaryPoint_atBot (path D.positive).torusPoint_finish
    · exact key (nhdsGT_neBot _) ((hne i).filter_mono (nhdsGT_le_nhdsNE _)) (hlr i).2
        (D.tendsto_boundaryPoint_right i) (path (D.negative i)).torusPoint_start
  have hend : φ ((Fin.snoc (fun i => (path (D.negative i)).finishAngles)
      (path D.positive).startAngles : Fin (D.arity + 1) → Fin 2 → ℝ) j 0) =
        φ ((Fin.snoc left top : Fin (D.arity + 1) → Fin 2 → ℝ) j 0) := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa using key atTop_neBot (eventually_all.2 fun i => eventually_ne_atTop _) ht
        D.tendsto_boundaryPoint_atTop (path D.positive).torusPoint_start
    · simpa using key (nhdsLT_neBot _) ((hne i).filter_mono (nhdsLT_le_nhdsNE _)) (hlr i).1
        (D.tendsto_boundaryPoint_left i) (path (D.negative i)).torusPoint_finish
  have hcons : ∀ (a : Fin 2 → ℝ) (f : Fin D.arity → Fin 2 → ℝ),
      (Fin.cons (T a) (fun i => T (f i)) : Fin (D.arity + 1) → Fin 2 → ℝ) j =
        T ((Fin.cons a f : Fin (D.arity + 1) → Fin 2 → ℝ) j) := fun a f => by
    refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  have hsnoc : ∀ (a : Fin 2 → ℝ) (f : Fin D.arity → Fin 2 → ℝ),
      (Fin.snoc (fun i => T (f i)) (T a) : Fin (D.arity + 1) → Fin 2 → ℝ) j =
        T ((Fin.snoc f a : Fin (D.arity + 1) → Fin 2 → ℝ) j) := fun a f => by
    refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  refine (congrArg₂ (· - ·) (congrArg₂ (· + ·)
    (congrFun (hcons (path D.positive).finishAngles fun i => (path (D.negative i)).startAngles) l)
    (congrArg₂ (· - ·) (congrFun (hsnoc top left) l) (congrFun (hcons bot right) l)))
    (congrFun (hsnoc (path D.positive).startAngles fun i => (path (D.negative i)).finishAngles)
      l)).trans ?_
  fin_cases l
  · exact hA j 0
  · have h1 := hA j 1
    simp only [T, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith

/-- **The Seifert normal field does not matter**: for another field some endpoint paths give every
disc the same classes of its boundary arcs and the same weights. -/
theorem exists_hasArcClasses_iff (hN : IsSeifertNormal K N) (hN' : IsSeifertNormal K N')
    (path : ∀ c, CappingCoord K N c) :
    ∃ path' : ∀ c, CappingCoord K N' c, ∀ {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J),
      (∀ A, D.HasArcTurns hN' path' A ↔ D.HasArcTurns hN path A) ∧
        ∀ {w : Space → Space} (hw : IsDualField K w) (m : Fin 3 → ℤ),
          D.HasWeight hN' path' hw m ↔ D.HasWeight hN path hw m := by
  obtain ⟨φ, hφ, hp, h⟩ := hN.exists_periodic_angle hN'
  have h' : ∀ s θ, torusPoint K N s θ = torusPoint K N' s (θ + -φ s) := fun s θ => by
    rw [h, add_assoc, neg_add_cancel, add_zero]
  have hpath : (fun c => ((path c).turnBack h).turnBack h') = path := funext fun c => by
    simp [CappingCoord.turnBack]
  refine ⟨fun c => (path c).turnBack h, fun D => ?_⟩
  have key : ∀ A, D.HasArcTurns hN' (fun c => (path c).turnBack h) A ↔
      D.HasArcTurns hN path A := fun A => ⟨fun hA => by
    simpa only [hpath] using hA.turnBack hN hφ.continuous.neg (fun s => congrArg Neg.neg (hp s)) h',
    fun hA => hA.turnBack hN' hφ.continuous hp h⟩
  exact ⟨key, fun hw m => by simp only [HasWeight, key]⟩

end ConeDisc

end KnotContact
