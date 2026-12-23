import Canon.Published2.Spectrum.SphereLevels

/-!
# The smash product with a sphere and with a cube modulo its boundary

For a sequential spectrum `E` the `m`-fold suspension `E ∧ S^m` is the smash product of `E` with the
cube `I^m` modulo its boundary.

* `Published2.SphereSmash.cubeIso`: the isomorphism.
-/

universe u

open CategoryTheory SequentialSpectrum Published2.Spectrum
open scoped unitInterval Topology

namespace Published2.SphereSmash

/-- The smash product with the cube `I^m` modulo its boundary, as a functor. -/
def cubeSmash (m : ℕ) : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj E := E.smashPair (Fin m → I) (Cube.boundary (Fin m)) 0
  map f := smashPairMap (Fin m → I) (Cube.boundary (Fin m)) f 0
  map_id _ := hom_ext fun _ => Quot.ind fun _ => rfl
  map_comp _ _ := hom_ext fun _ => Quot.ind fun _ => rfl

/-- A cube of dimension `m + 1` is in the boundary if its last coordinate is an end of the interval
or if its other coordinates are in the boundary. -/
theorem mem_boundary_succ {m : ℕ} (s : Fin (m + 1) → I) :
    s ∈ Cube.boundary (Fin (m + 1)) ↔
      Fin.init s ∈ Cube.boundary (Fin m) ∨ s (Fin.last m) ∈ ({0, 1} : Set I) := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr hi
    | cast i => exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | h)
    · exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last m, h⟩

variable (E : SequentialSpectrum.{u}) (m : ℕ)

/-- The map `E ∧ (I^{m+1}/∂) → (E ∧ (I^m/∂)) ∧ S¹`, `[x, s] ↦ [[x, (s_1, …, s_m)], s_{m+1}]`. -/
def split : (cubeSmash (m + 1)).obj E ⟶ ((cubeSmash m).obj E).suspension where
  app n := ⟨Quot.lift (fun p : E.space n × (Fin (m + 1) → I) =>
      ((cubeSmash m).obj E).suspensionMk n (Quot.mk _ (p.1, Fin.init p.2), p.2 (Fin.last m)))
      fun p q h => by
        have key (r : E.space n × (Fin (m + 1) → I)) (hr : E.IsCollapsed _ (Cube.boundary _) n r) :
            ((cubeSmash m).obj E).IsCollapsed I {0, 1} n
              (Quot.mk _ (r.1, Fin.init r.2), r.2 (Fin.last m)) := by
          rcases hr with h | h
          · exact Or.inl (E.smashSpace_eq_base 0 (Or.inl h))
          · exact ((mem_boundary_succ r.2).1 h).imp (fun h => E.smashSpace_eq_base 0 (Or.inr h)) id
        exact Quot.sound ⟨key p h.1, key q h.2⟩,
    continuous_quot_lift _ (by fun_prop)⟩
  app_base n := rfl
  app_structMap n t := Quot.ind fun p => rfl

/-- The map `(E ∧ (I^m/∂)) × I → E ∧ (I^{m+1}/∂)`, `([x, s], t) ↦ [x, (s, t)]`, on points. -/
def joinFun (n : ℕ) (p : ((cubeSmash m).obj E).space n × I) : ((cubeSmash (m + 1)).obj E).space n :=
  Quot.lift (fun q : E.space n × (Fin m → I) =>
      (Quot.mk _ (q.1, (Fin.snoc q.2 p.2 : Fin (m + 1) → I)) : E.SmashSpace _ (Cube.boundary _) n))
    (fun q r h => by
      have key (a : E.space n × (Fin m → I)) (ha : E.IsCollapsed _ (Cube.boundary _) n a) :
          E.IsCollapsed _ (Cube.boundary _) n (a.1, (Fin.snoc a.2 p.2 : Fin (m + 1) → I)) :=
        ha.imp id fun h => (mem_boundary_succ _).2 (Or.inl (by simpa using h))
      exact Quot.sound ⟨key q h.1, key r h.2⟩) p.1

/-- The map `([x, s], t) ↦ [x, (s, t)]` is continuous. -/
theorem continuous_joinFun (n : ℕ) : Continuous (joinFun E m n) :=
  isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_quot_mk.comp
    ((continuous_fst.comp continuous_fst).prodMk (Continuous.finSnoc
      (continuous_snd.comp continuous_fst) continuous_snd)))

/-- The map `([x, s], t) ↦ [x, (s, t)]` sends the collapsed points to the base point. -/
theorem joinFun_eq_base {n : ℕ} {p : ((cubeSmash m).obj E).space n × I}
    (hp : ((cubeSmash m).obj E).IsCollapsed I {0, 1} n p) :
    joinFun E m n p = ((cubeSmash (m + 1)).obj E).base n := by
  obtain ⟨z, t⟩ := p
  rcases hp with h | h
  · subst h
    exact E.smashSpace_eq_base 0 (Or.inl rfl)
  · induction z using Quot.ind with
    | _ q => exact E.smashSpace_eq_base 0 (Or.inr ((mem_boundary_succ _).2 (Or.inr (by simpa using h))))

/-- The map `(E ∧ (I^m/∂)) ∧ S¹ → E ∧ (I^{m+1}/∂)`, `[[x, s], t] ↦ [x, (s, t)]`. -/
def join : ((cubeSmash m).obj E).suspension ⟶ (cubeSmash (m + 1)).obj E where
  app n := ⟨Quot.lift (joinFun E m n) fun _ _ h =>
      (joinFun_eq_base E m h.1).trans (joinFun_eq_base E m h.2).symm,
    continuous_quot_lift _ (continuous_joinFun E m n)⟩
  app_base n := joinFun_eq_base E m (p := (((cubeSmash m).obj E).base n, 0)) (Or.inl rfl)
  app_structMap n t := Quot.ind fun ⟨z, r⟩ => by
    induction z using Quot.ind with
    | _ q => rfl

/-- The second map is a left inverse of the first one. -/
theorem split_join : split E m ≫ join E m = 𝟙 _ :=
  hom_ext fun n => Quot.ind fun p =>
    congrArg (fun s => (Quot.mk _ (p.1, s) : E.SmashSpace _ (Cube.boundary _) n))
      (Fin.snoc_init_self p.2)

/-- The second map is a right inverse of the first one. -/
theorem join_split : join E m ≫ split E m = 𝟙 _ := by
  refine hom_ext fun n => ?_
  rintro ⟨⟨q⟩, r⟩
  exact congrArg₂ (fun a b => ((cubeSmash m).obj E).suspensionMk n (Quot.mk _ (q.1, a), b))
    (Fin.init_snoc (α := fun _ => I) r q.2) (Fin.snoc_last (α := fun _ => I) r q.2)

/-- The isomorphism `E ∧ (I^{m+1}/∂) ≅ (E ∧ (I^m/∂)) ∧ S¹`,
`[x, s] ↦ [[x, (s_1, …, s_m)], s_{m+1}]`, natural in `E`. -/
def splitIso : cubeSmash (m + 1) ≅ cubeSmash m ⋙ suspensionFunctor.{u} :=
  NatIso.ofComponents (fun E => ⟨split E m, join E m, split_join E m, join_split E m⟩)
    fun _ => hom_ext fun _ => Quot.ind fun _ => rfl

/-- The points that are collapsed in the smash product with the cube of dimension zero. -/
theorem eq_base_of_isCollapsed {n : ℕ} {p : E.space n × (Fin 0 → I)}
    (hp : E.IsCollapsed _ (Cube.boundary (Fin 0)) n p) : p.1 = E.base n :=
  hp.resolve_right fun ⟨i, _⟩ => i.elim0

/-- The isomorphism `E ≅ E ∧ (I^0/∂)`, `x ↦ [x, ()]`, natural in `E`. -/
def zeroIso : 𝟭 SequentialSpectrum.{u} ≅ cubeSmash 0 :=
  NatIso.ofComponents (fun E =>
    { hom :=
        { app := fun n => ⟨fun x => Quot.mk _ (x, 0), by fun_prop⟩
          app_base := fun _ => rfl
          app_structMap := fun _ _ _ => rfl }
      inv :=
        { app := fun n => ⟨Quot.lift Prod.fst fun _ _ h =>
              (eq_base_of_isCollapsed E h.1).trans (eq_base_of_isCollapsed E h.2).symm,
            continuous_quot_lift _ continuous_fst⟩
          app_base := fun _ => rfl
          app_structMap := fun _ _ => Quot.ind fun _ => rfl }
      hom_inv_id := rfl
      inv_hom_id := hom_ext fun n => Quot.ind fun p =>
        congrArg (fun s => (Quot.mk _ (p.1, s) : E.SmashSpace _ (Cube.boundary (Fin 0)) n))
          (Subsingleton.elim 0 p.2) })
    fun _ => rfl

/-- The isomorphism `E ∧ S^m ≅ E ∧ (I^m/∂)`, natural in `E`. -/
def cubeIso : ∀ m, sphereSmash.{u} m ≅ cubeSmash m
  | 0 => zeroIso
  | m + 1 => Functor.isoWhiskerRight (cubeIso m) suspensionFunctor ≪≫ (splitIso m).symm

end Published2.SphereSmash
