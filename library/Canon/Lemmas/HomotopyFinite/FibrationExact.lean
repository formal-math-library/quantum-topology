/-
The homotopy exact sequence of a Serre fibration, in the form that counts orders of groups.
-/
import Canon.Topology.Category.DeltaGenerated.Quillen.Fibre
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Mathlib.GroupTheory.Index

/-!
# The exact sequence of a Serre fibration

For a Serre fibration `p : E → B`, a point `b` and a point `e` of the fibre over `b`, a cube of
`B` lifts to a homotopy of cubes of `E` starting at `e`, and its end is a cube of the fibre: this
is the connecting map `π_{k+1}(B, b) → π_k(F, e)`, in every degree `k ≥ 0`.  Its range is the set
of classes that become trivial in `E`, and two classes of `B` have the same image exactly when
they differ by the image of `π_{k+1}(E, e)`.  So `|range| · |image of p| = |π_{k+1}(B, b)|`.

## Main results

* `HomotopyFinite.mem_range_connecting`: exactness at the fibre.
* `HomotopyFinite.card_range_connecting_mul`: exactness at the base, counted.
* `HomotopyFinite.range_inclHom`: exactness at the total space.
-/

open DeltaGeneratedQuillen Topology
open scoped unitInterval Topology.Homotopy

noncomputable section

namespace HomotopyFinite

section Cubes

variable {X : Type*} [TopologicalSpace X] {x : X} {k : ℕ}

/-- A homotopy rel boundary of constant cubes, as a cube of one more dimension: the time is the
first coordinate. -/
def loopOfHomotopy
    (h : (ContinuousMap.const (I^(Fin k)) x).HomotopyRel (ContinuousMap.const _ x)
      (Cube.boundary (Fin k))) : Ω^ (Fin (k + 1)) X x :=
  ⟨⟨fun c => h (c 0, cubeTail c),
      h.continuous.comp ((continuous_apply 0).prodMk (continuous_cubeTail k))⟩,
    fun c hc => by
      rcases (mem_boundary_succ_iff c).1 hc with (h0 | h1) | hb
      · exact (congrArg (fun t => h (t, cubeTail c)) h0).trans (h.apply_zero _)
      · exact (congrArg (fun t => h (t, cubeTail c)) h1).trans (h.apply_one _)
      · exact h.eq_fst _ hb⟩

/-- The value of the cube made from a homotopy. -/
theorem loopOfHomotopy_apply
    (h : (ContinuousMap.const (I^(Fin k)) x).HomotopyRel (ContinuousMap.const _ x)
      (Cube.boundary (Fin k))) (c : I^(Fin (k + 1))) :
    loopOfHomotopy h c = h (c 0, cubeTail c) := rfl

/-- A cube as a homotopy rel boundary of constant cubes, the time being the first coordinate. -/
def homotopyOfLoop (γ : Ω^ (Fin (k + 1)) X x) :
    (ContinuousMap.const (I^(Fin k)) x).HomotopyRel (ContinuousMap.const _ x)
      (Cube.boundary (Fin k)) where
  toFun q := γ (cubeCons q.1 q.2)
  continuous_toFun := (map_continuous γ).comp (continuous_cubeCons k)
  map_zero_left _ := γ.2 _ ((mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl)))
  map_one_left _ := γ.2 _ ((mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl)))
  prop' _ _ hc := γ.2 _ ((mem_boundary_succ_iff _).2 (Or.inr hc))

/-- The class of a cube in the homotopy group. -/
def cls {n : ℕ} (γ : Ω^ (Fin n) X x) : π_ n X x := Quotient.mk (GenLoop.Homotopic.setoid _ _) γ

/-- Composition of homotopies is multiplication of cubes. -/
theorem mk_loopOfHomotopy_trans
    (h h' : (ContinuousMap.const (I^(Fin k)) x).HomotopyRel (ContinuousMap.const _ x)
      (Cube.boundary (Fin k))) :
    cls (loopOfHomotopy (h.trans h')) = cls (loopOfHomotopy h') * cls (loopOfHomotopy h) := by
  suffices e : loopOfHomotopy (h.trans h') =
      GenLoop.transAt 0 (loopOfHomotopy h) (loopOfHomotopy h') from
    (congrArg (Quotient.mk _) e).trans (HomotopyGroup.mul_spec (i := 0)
      (p := loopOfHomotopy h') (q := loopOfHomotopy h)).symm
  refine GenLoop.ext _ _ fun c => ?_
  rw [loopOfHomotopy_apply, ContinuousMap.HomotopyRel.trans_apply, transAt_apply]
  have htail (v : I) : cubeTail (Function.update c 0 v) = cubeTail c :=
    funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
  split_ifs with hc
  · rw [loopOfHomotopy_apply, stretchPt, Function.update_self, htail]
    refine congrArg (fun t => h (t, cubeTail c)) (Subtype.ext ?_)
    rw [coe_projI_of_mem] <;> linarith [unitInterval.nonneg (c 0)]
  · rw [loopOfHomotopy_apply, stretchPt, Function.update_self, htail]
    refine congrArg (fun t => h' (t, cubeTail c)) (Subtype.ext ?_)
    rw [coe_projI_of_mem] <;> linarith [unitInterval.le_one (c 0)]

/-- The reversed homotopy gives the inverse class. -/
theorem mk_loopOfHomotopy_symm
    (h : (ContinuousMap.const (I^(Fin k)) x).HomotopyRel (ContinuousMap.const _ x)
      (Cube.boundary (Fin k))) :
    cls (loopOfHomotopy h.symm) = (cls (loopOfHomotopy h))⁻¹ := by
  suffices e : loopOfHomotopy h.symm = GenLoop.symmAt 0 (loopOfHomotopy h) from
    (congrArg (Quotient.mk _) e).trans (HomotopyGroup.inv_spec (i := 0)
      (p := loopOfHomotopy h)).symm
  refine GenLoop.ext _ _ fun c => ?_
  show h (σ (c 0), cubeTail c) = _
  simp only [GenLoop.symmAt, GenLoop.coe_copy, loopOfHomotopy_apply, if_true]
  refine congrArg (fun z => h (σ (c 0), z)) (funext fun j => ?_)
  simp [cubeTail, Fin.succ_ne_zero]

end Cubes

section Fibration

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) {b : B} {k : ℕ}

/-- The fibre of a map over a point. -/
abbrev Fibre (b : B) : Type _ := {e : E // p e = b}

/-- The inclusion of a fibre. -/
def fibreIncl (b : B) : C(Fibre p b, E) := ⟨Subtype.val, continuous_subtype_val⟩

variable {p}

/-- A homotopy of cubes of `E` between cubes over `b`, as a homotopy of constant cubes of `B`. -/
def projHomotopy {f₁ f₂ : C(I^(Fin k), E)} (G : f₁.HomotopyRel f₂ (Cube.boundary (Fin k)))
    (h₁ : ∀ c, p (f₁ c) = b) (h₂ : ∀ c, p (f₂ c) = b) :
    (ContinuousMap.const (I^(Fin k)) b).HomotopyRel (ContinuousMap.const _ b)
      (Cube.boundary (Fin k)) :=
  (G.compContinuousMap p).cast (ContinuousMap.ext h₁) (ContinuousMap.ext h₂)

/-- The value of the projected homotopy. -/
theorem projHomotopy_apply {f₁ f₂ : C(I^(Fin k), E)}
    (G : f₁.HomotopyRel f₂ (Cube.boundary (Fin k))) (h₁ : ∀ c, p (f₁ c) = b)
    (h₂ : ∀ c, p (f₂ c) = b) (q : I × (I^(Fin k))) : projHomotopy G h₁ h₂ q = p (G q) := rfl

/-- Projection commutes with composition of homotopies. -/
theorem projHomotopy_trans {f₁ f₂ f₃ : C(I^(Fin k), E)}
    (G : f₁.HomotopyRel f₂ (Cube.boundary (Fin k)))
    (G' : f₂.HomotopyRel f₃ (Cube.boundary (Fin k))) (h₁ : ∀ c, p (f₁ c) = b)
    (h₂ : ∀ c, p (f₂ c) = b) (h₃ : ∀ c, p (f₃ c) = b) :
    projHomotopy (G.trans G') h₁ h₃ = (projHomotopy G h₁ h₂).trans (projHomotopy G' h₂ h₃) := by
  refine ContinuousMap.HomotopyWith.ext fun q => ?_
  rw [projHomotopy_apply, ContinuousMap.HomotopyRel.trans_apply,
    ContinuousMap.HomotopyRel.trans_apply]
  split_ifs <;> rfl

/-- A lift of a cube `γ` of the base from the point `e` of the fibre: a homotopy of cubes of `E`
over `γ`, from the constant cube at `e` to the cube `f` of the fibre. -/
def IsLift (e : Fibre p b) (γ : Ω^ (Fin (k + 1)) B b) (f : Ω^ (Fin k) (Fibre p b) e) : Prop :=
  ∃ G : (ContinuousMap.const (I^(Fin k)) e.1).HomotopyRel ((fibreIncl p b).comp f.1)
      (Cube.boundary (Fin k)), ∀ q, p (G q) = γ (cubeCons q.1 q.2)

/-- A homotopy from the constant cube to a cube of the fibre is a lift of its projection. -/
theorem isLift_loopOfHomotopy {e : Fibre p b} {f : Ω^ (Fin k) (Fibre p b) e}
    (G : (ContinuousMap.const (I^(Fin k)) e.1).HomotopyRel ((fibreIncl p b).comp f.1)
      (Cube.boundary (Fin k))) :
    IsLift e (loopOfHomotopy (projHomotopy G (fun _ => e.2) (fun c => (f.1 c).2))) f :=
  ⟨G, fun _ => rfl⟩

/-- A lift determines its cube. -/
theorem eq_loopOfHomotopy {e : Fibre p b} {γ : Ω^ (Fin (k + 1)) B b}
    {f : Ω^ (Fin k) (Fibre p b) e}
    {G : (ContinuousMap.const (I^(Fin k)) e.1).HomotopyRel ((fibreIncl p b).comp f.1)
      (Cube.boundary (Fin k))} (hG : ∀ q, p (G q) = γ (cubeCons q.1 q.2)) :
    γ = loopOfHomotopy (projHomotopy G (fun _ => e.2) (fun c => (f.1 c).2)) :=
  GenLoop.ext _ _ fun c => by
    exact (congrArg γ (cubeCons_self c)).symm.trans (hG (c 0, cubeTail c)).symm

/-- The projection on a homotopy group, as a homomorphism. -/
def projHom (e : Fibre p b) (k : ℕ) : π_ (k + 1) E e.1 →* π_ (k + 1) B b :=
  MonoidHom.mk' (piMap p e.2 (k + 1)) (piMap_mul p e.2 k)

/-- The inclusion of the fibre on a homotopy group, as a homomorphism. -/
def inclHom (e : Fibre p b) (k : ℕ) : π_ (k + 1) (Fibre p b) e →* π_ (k + 1) E e.1 :=
  MonoidHom.mk' (piMap (fibreIncl p b) rfl (k + 1)) (piMap_mul (fibreIncl p b) rfl k)

variable (hp : IsSerreFibration p)
include hp

/-- A homotopy rel boundary of the projection of a cube lifts to a homotopy rel boundary. -/
theorem exists_lift_homotopyRel {f : C(I^(Fin k), E)} {g : C(I^(Fin k), B)}
    (K : (p.comp f).HomotopyRel g (Cube.boundary (Fin k))) :
    ∃ (f' : C(I^(Fin k), E)) (G : f.HomotopyRel f' (Cube.boundary (Fin k))),
      ∀ q, p (G q) = K q := by
  obtain ⟨G, hG0, hGb, hpG⟩ := exists_lift_rel hp k f
    ⟨fun q => f q.1, f.continuous.comp (continuous_subtype_val.comp continuous_fst)⟩
    ⟨fun q => K (q.2, q.1), K.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
    (fun _ => rfl) (fun c => K.apply_zero c) (fun c t => K.eq_fst t c.2)
  exact ⟨G.comp ⟨fun c => (c, 1), by fun_prop⟩,
    { toFun := fun q => G (q.2, q.1)
      continuous_toFun := G.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := hG0
      map_one_left := fun _ => rfl
      prop' := fun t c hc => hGb ⟨c, hc⟩ t },
    fun q => DFunLike.congr_fun hpG (q.2, q.1)⟩

/-- Every cube of the base has a lift from every point of the fibre. -/
theorem exists_isLift (e : Fibre p b) (γ : Ω^ (Fin (k + 1)) B b) :
    ∃ f : Ω^ (Fin k) (Fibre p b) e, IsLift e γ f := by
  obtain ⟨f', G, hG⟩ := exists_lift_homotopyRel hp (f := ContinuousMap.const (I^(Fin k)) e.1)
    ((homotopyOfLoop γ).cast (f₀ := ContinuousMap.const (I^(Fin k)) b)
      (ContinuousMap.ext fun _ => e.2.symm) rfl)
  have hf : ∀ c, p (f' c) = b := fun c => by
    rw [← G.apply_one c, hG]
    exact (homotopyOfLoop γ).apply_one c
  exact ⟨⟨⟨fun c => ⟨f' c, hf c⟩, f'.continuous.subtype_mk _⟩,
    fun c hc => Subtype.ext (G.fst_eq_snd hc).symm⟩, G, hG⟩

/-- Lifts of homotopic cubes end in cubes homotopic in the fibre. -/
theorem homotopic_of_isLift {e : Fibre p b} {γ γ' : Ω^ (Fin (k + 1)) B b}
    {f f' : Ω^ (Fin k) (Fibre p b) e} (h : IsLift e γ f) (h' : IsLift e γ' f')
    (hγ : GenLoop.Homotopic γ γ') : GenLoop.Homotopic f f' := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hG'⟩ := h'
  obtain ⟨M⟩ := hγ
  have hG0 : ∀ c, G (0, c) = e.1 := fun c => G.apply_zero c
  have hG'0 : ∀ c, G' (0, c) = e.1 := fun c => G'.apply_zero c
  have hGb : ∀ t, ∀ c ∈ Cube.boundary (Fin k), G (t, c) = e.1 := fun t c hc => G.eq_fst t hc
  have hG'b : ∀ t, ∀ c ∈ Cube.boundary (Fin k), G' (t, c) = e.1 := fun t c hc => G'.eq_fst t hc
  let side : C(Cube.boundary (Fin (k + 1)) × I, E) :=
    ⟨fun q => if (q.1.1 0 : ℝ) ≤ 1 / 2 then G (q.2, cubeTail q.1.1)
      else G' (q.2, cubeTail q.1.1), by
      have ht : Continuous fun q : Cube.boundary (Fin (k + 1)) × I =>
          (q.2, cubeTail q.1.1) :=
        continuous_snd.prodMk ((continuous_cubeTail k).comp
          (continuous_subtype_val.comp continuous_fst))
      refine (G.continuous.comp ht).if_le (G'.continuous.comp ht)
        (continuous_subtype_val.comp ((continuous_apply 0).comp
          (continuous_subtype_val.comp continuous_fst))) continuous_const
        fun q hq => ?_
      rcases (mem_boundary_succ_iff q.1.1).1 q.1.2 with (h0 | h0) | h0
      · norm_num [h0] at hq
      · norm_num [h0] at hq
      · exact (hGb _ _ h0).trans (hG'b _ _ h0).symm⟩
  obtain ⟨Φ, hΦ0, hΦb, hpΦ⟩ := exists_lift_rel hp (k + 1) (ContinuousMap.const _ e.1) side
    ⟨fun q => M (q.1 0, cubeCons q.2 (cubeTail q.1)), M.continuous.comp
      (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_cubeCons k).comp
        (continuous_snd.prodMk ((continuous_cubeTail k).comp continuous_fst))))⟩
    (fun c => by
      show (if (c.1 0 : ℝ) ≤ 1 / 2 then G (0, cubeTail c.1) else G' (0, cubeTail c.1)) = e.1
      split_ifs
      exacts [hG0 _, hG'0 _])
    (fun c => by
      show M (c 0, cubeCons 0 (cubeTail c)) = p e.1
      have hb : cubeCons (0 : I) (cubeTail c) ∈ Cube.boundary (Fin (k + 1)) :=
        (mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl))
      rw [M.eq_fst _ hb, e.2]
      exact γ.2 _ hb)
    (fun c t => by
      show M (c.1 0, cubeCons t (cubeTail c.1)) =
        p (if (c.1 0 : ℝ) ≤ 1 / 2 then G (t, cubeTail c.1) else G' (t, cubeTail c.1))
      rcases (mem_boundary_succ_iff c.1).1 c.2 with (h0 | h0) | h0
      · rw [h0, if_pos (by norm_num), hG]
        exact M.apply_zero _
      · rw [h0, if_neg (by norm_num), hG']
        exact M.apply_one _
      · have hb : cubeCons t (cubeTail c.1) ∈ Cube.boundary (Fin (k + 1)) :=
          (mem_boundary_succ_iff _).2 (Or.inr h0)
        rw [M.eq_fst _ hb]
        split_ifs
        · exact ((hG (t, cubeTail c.1)).symm)
        · exact (hG (t, cubeTail c.1)).symm.trans
            (congrArg p ((hGb t (cubeTail c.1) h0).trans (hG'b t (cubeTail c.1) h0).symm)))
  let top : C(I × (I^(Fin k)), (I^(Fin (k + 1))) × I) :=
    ⟨fun q => (cubeCons q.1 q.2, 1), (continuous_cubeCons k).prodMk continuous_const⟩
  have hΨ : ∀ q : I × (I^(Fin k)), p (Φ (top q)) = b := fun q => by
    have hb : cubeCons (1 : I) q.2 ∈ Cube.boundary (Fin (k + 1)) :=
      (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))
    exact (DFunLike.congr_fun hpΦ (top q)).trans ((M.eq_fst q.1 hb).trans (γ.2 _ hb))
  refine ⟨{
    toFun := fun q => ⟨Φ (top q), hΨ q⟩
    continuous_toFun := (Φ.continuous.comp top.continuous).subtype_mk _
    map_zero_left := fun c => Subtype.ext ?_
    map_one_left := fun c => Subtype.ext ?_
    prop' := fun t c hc => Subtype.ext ?_ }⟩
  · refine (hΦb ⟨cubeCons 0 c, (mem_boundary_succ_iff _).2 (Or.inl (Or.inl rfl))⟩ 1).trans ?_
    show (if ((0 : I) : ℝ) ≤ 1 / 2 then G (1, c) else G' (1, c)) = _
    rw [if_pos (by norm_num), G.apply_one]
    rfl
  · refine (hΦb ⟨cubeCons 1 c, (mem_boundary_succ_iff _).2 (Or.inl (Or.inr rfl))⟩ 1).trans ?_
    show (if ((1 : I) : ℝ) ≤ 1 / 2 then G (1, c) else G' (1, c)) = _
    rw [if_neg (by norm_num), G'.apply_one]
    rfl
  · refine (hΦb ⟨cubeCons t c, (mem_boundary_succ_iff _).2 (Or.inr hc)⟩ 1).trans ?_
    show (if (t : ℝ) ≤ 1 / 2 then G (1, c) else G' (1, c)) = (f.1 c).1
    rw [show (f.1 c).1 = e.1 from congrArg Subtype.val (f.2 c hc)]
    split_ifs
    exacts [hGb _ _ hc, hG'b _ _ hc]

/-- The connecting map from `π_{k+1}` of the base to `π_k` of the fibre. -/
def connecting (e : Fibre p b) (k : ℕ) : π_ (k + 1) B b → π_ k (Fibre p b) e :=
  Quotient.lift (fun γ => ⟦(exists_isLift hp e γ).choose⟧) fun γ γ' h =>
    Quotient.sound (homotopic_of_isLift hp (exists_isLift hp e γ).choose_spec
      (exists_isLift hp e γ').choose_spec h)

/-- The connecting map on a class is the end of any lift. -/
theorem connecting_mk {e : Fibre p b} {γ : Ω^ (Fin (k + 1)) B b}
    {f : Ω^ (Fin k) (Fibre p b) e} (h : IsLift e γ f) : connecting hp e k ⟦γ⟧ = ⟦f⟧ :=
  Quotient.sound (homotopic_of_isLift hp (exists_isLift hp e γ).choose_spec h
    (GenLoop.Homotopic.refl γ))

/-- **Exactness at the fibre.** -/
theorem mem_range_connecting (e : Fibre p b) (a : π_ k (Fibre p b) e) :
    a ∈ Set.range (connecting hp e k) ↔
      piMap (fibreIncl p b) (y := e.1) rfl k a = ⟦GenLoop.const⟧ := by
  constructor
  · rintro ⟨a', rfl⟩
    induction a' using Quotient.inductionOn with
    | h γ =>
      obtain ⟨f, hf⟩ := exists_isLift hp e γ
      rw [connecting_mk hp hf]
      obtain ⟨G, -⟩ := hf
      exact Quotient.sound ⟨G.symm⟩
  · induction a using Quotient.inductionOn with
    | h f =>
      intro h
      obtain ⟨H⟩ : ((fibreIncl p b).comp f.1).HomotopicRel (ContinuousMap.const _ e.1)
          (Cube.boundary (Fin k)) := Quotient.exact h
      exact ⟨_, connecting_mk hp (isLift_loopOfHomotopy H.symm)⟩

/-- **Exactness at the base**: two classes have the same image exactly when they differ by the
image of a class of the total space. -/
theorem connecting_eq_iff (e : Fibre p b) (a a' : π_ (k + 1) B b) :
    connecting hp e k a = connecting hp e k a' ↔ a'⁻¹ * a ∈ (projHom e k).range := by
  induction a, a' using Quotient.inductionOn₂ with
  | h γ γ' =>
    change connecting hp e k (cls γ) = connecting hp e k (cls γ') ↔
      (cls γ')⁻¹ * cls γ ∈ (projHom e k).range
    obtain ⟨f, G, hG⟩ := exists_isLift hp e γ
    obtain ⟨f', G', hG'⟩ := exists_isLift hp e γ'
    have h₀ : ∀ c : I^(Fin k), p ((ContinuousMap.const (I^(Fin k)) e.1) c) = b := fun _ => e.2
    have h₁ : ∀ c : I^(Fin k), p (((fibreIncl p b).comp f.1) c) = b := fun c => (f.1 c).2
    have h₂ : ∀ c : I^(Fin k), p (((fibreIncl p b).comp f'.1) c) = b := fun c => (f'.1 c).2
    have eγ : cls (loopOfHomotopy (projHomotopy G h₀ h₁)) = cls γ :=
      congrArg cls (eq_loopOfHomotopy hG).symm
    have eγ' : cls (loopOfHomotopy (projHomotopy G' h₀ h₂)) = cls γ' :=
      congrArg cls (eq_loopOfHomotopy hG').symm
    have hcγ : connecting hp e k (cls γ) = cls f := connecting_mk hp ⟨G, hG⟩
    have hcγ' : connecting hp e k (cls γ') = cls f' := connecting_mk hp ⟨G', hG'⟩
    constructor
    · intro h
      obtain ⟨L⟩ : f.1.HomotopicRel f'.1 (Cube.boundary (Fin k)) :=
        Quotient.exact (hcγ.symm.trans (h.trans hcγ'))
      refine ⟨cls (loopOfHomotopy
        ((G.trans (L.compContinuousMap (fibreIncl p b))).trans G'.symm)), ?_⟩
      have e₁ : projHom e k (cls (loopOfHomotopy
          ((G.trans (L.compContinuousMap (fibreIncl p b))).trans G'.symm))) =
          cls (loopOfHomotopy (projHomotopy
            ((G.trans (L.compContinuousMap (fibreIncl p b))).trans G'.symm) h₀ h₀)) :=
        congrArg cls (GenLoop.ext _ _ fun _ => rfl)
      have e₂ : cls (loopOfHomotopy (projHomotopy (L.compContinuousMap (fibreIncl p b)) h₁ h₂)) =
          1 := congrArg cls (GenLoop.ext _ GenLoop.const fun c => (L (c 0, cubeTail c)).2)
      have e₃ : cls (loopOfHomotopy (projHomotopy G'.symm h₂ h₀)) = (cls γ')⁻¹ :=
        (congrArg cls (GenLoop.ext _ (loopOfHomotopy (projHomotopy G' h₀ h₂).symm)
          fun _ => rfl)).trans ((mk_loopOfHomotopy_symm _).trans (congrArg _ eγ'))
      rw [e₁, projHomotopy_trans _ _ h₀ h₂ h₀, mk_loopOfHomotopy_trans,
        projHomotopy_trans _ _ h₀ h₁ h₂, mk_loopOfHomotopy_trans, e₂, e₃, eγ, one_mul]
    · rintro ⟨d, hd⟩
      induction d using Quotient.inductionOn with
      | h δ =>
        have e₂ : cls (loopOfHomotopy (projHomotopy (homotopyOfLoop δ) h₀ h₀)) =
            (cls γ')⁻¹ * cls γ :=
          (congrArg cls (GenLoop.ext _ (loopMap p e.2 (k + 1) δ) fun c =>
            congrArg (fun z => p (δ z)) (cubeCons_self c))).trans hd
        have e₁ : cls (loopOfHomotopy (projHomotopy ((homotopyOfLoop δ).trans G') h₀ h₂)) =
            cls γ := by
          rw [projHomotopy_trans _ _ h₀ h₀ h₂, mk_loopOfHomotopy_trans, e₂, eγ',
            mul_inv_cancel_left]
        rw [hcγ', ← e₁]
        exact connecting_mk hp (isLift_loopOfHomotopy _)

/-- The range of the connecting map has as many elements as the cosets of the image of `p`. -/
theorem card_range_connecting_mul (e : Fibre p b) (k : ℕ) :
    Nat.card (Set.range (connecting hp e k)) * Nat.card (projHom e k).range =
      Nat.card (π_ (k + 1) B b) := by
  have h : ∀ a a', (QuotientGroup.leftRel (projHom e k).range) a a' ↔
      connecting hp e k a = connecting hp e k a' := fun a a' => by
    rw [eq_comm, connecting_eq_iff hp e a' a, QuotientGroup.leftRel_apply]
  have hbij : Function.Bijective fun q : π_ (k + 1) B b ⧸ (projHom e k).range =>
      (⟨Quotient.liftOn' q (connecting hp e k) fun a a' haa => (h a a').1 haa,
        q.inductionOn' fun a => ⟨a, rfl⟩⟩ : Set.range (connecting hp e k)) := by
    refine ⟨fun q q' hq => ?_, fun ⟨_, a, rfl⟩ => ⟨QuotientGroup.mk a, rfl⟩⟩
    induction q using Quotient.inductionOn' with
    | h a =>
      induction q' using Quotient.inductionOn' with
      | h a' => exact Quotient.sound' ((h a a').2 (congrArg Subtype.val hq))
  rw [← Nat.card_eq_of_bijective _ hbij, ← Subgroup.index_eq_card, Subgroup.index_mul_card]

/-- The classes killed by the inclusion are the range of the connecting map. -/
theorem coe_ker_inclHom (e : Fibre p b) (k : ℕ) :
    ((inclHom e k).ker : Set (π_ (k + 1) (Fibre p b) e)) =
      Set.range (connecting hp e (k + 1)) :=
  Set.ext fun a => (mem_range_connecting hp e a).symm

/-- **Exactness at the total space.** -/
theorem range_inclHom (e : Fibre p b) (k : ℕ) :
    (inclHom e k).range = (projHom e k).ker := by
  ext a
  constructor
  · rintro ⟨a', rfl⟩
    induction a' using Quotient.inductionOn with
    | h f => exact congrArg (Quotient.mk _) (GenLoop.ext _ _ fun c => (f.1 c).2)
  · induction a using Quotient.inductionOn with
    | h f =>
      intro h
      obtain ⟨K⟩ : (p.comp f.1).HomotopicRel (ContinuousMap.const _ b)
          (Cube.boundary (Fin (k + 1))) := Quotient.exact (MonoidHom.mem_ker.1 h)
      obtain ⟨f', G, hG⟩ := exists_lift_homotopyRel hp K
      have hf' : ∀ c, p (f' c) = b := fun c => by rw [← G.apply_one c, hG, K.apply_one]; rfl
      refine ⟨⟦⟨⟨fun c => ⟨f' c, hf' c⟩, f'.continuous.subtype_mk _⟩, fun c hc =>
        Subtype.ext ((G.fst_eq_snd hc).symm.trans (f.2 c hc))⟩⟧, ?_⟩
      exact Quotient.sound ⟨G.symm⟩

/-- **The orders in one step of the exact sequence.** -/
theorem card_fibre_mul (e : Fibre p b) (k : ℕ) :
    Nat.card (π_ (k + 1) (Fibre p b) e) *
        (Nat.card (projHom e (k + 1)).range * Nat.card (projHom e k).range) =
      Nat.card (π_ (k + 2) B b) * Nat.card (π_ (k + 1) E e.1) := by
  have h₁ := Subgroup.card_mul_index (inclHom e k).ker
  rw [Subgroup.index_ker, range_inclHom hp e k] at h₁
  have h₂ := Subgroup.card_mul_index (projHom e k).ker
  rw [Subgroup.index_ker] at h₂
  rw [← card_range_connecting_mul hp e (k + 1), ← h₁, ← h₂, ← SetLike.coe_sort_coe,
    coe_ker_inclHom hp e k]
  ring

/-- The fibre has a finite group in degree `k + 1` when the total space has one in that degree and
the base in the next. -/
theorem finite_fibre (e : Fibre p b) (k : ℕ) [Finite (π_ (k + 2) B b)]
    [Finite (π_ (k + 1) E e.1)] : Finite (π_ (k + 1) (Fibre p b) e) := by
  have : Finite (inclHom e k).ker := by
    rw [← SetLike.coe_sort_coe, coe_ker_inclHom hp e k]
    infer_instance
  have : Finite (π_ (k + 1) (Fibre p b) e ⧸ (inclHom e k).ker) :=
    Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (inclHom e k)).symm.toEquiv
  exact Finite.of_subgroup_quotient (inclHom e k).ker

/-- The fibre has a trivial group in degree `k + 1` when the total space has one in that degree
and the base in the next. -/
theorem subsingleton_fibre (e : Fibre p b) (k : ℕ) [Subsingleton (π_ (k + 2) B b)]
    [Subsingleton (π_ (k + 1) E e.1)] : Subsingleton (π_ (k + 1) (Fibre p b) e) := by
  refine ⟨fun a a' => inv_mul_eq_one.1 ?_⟩
  obtain ⟨c, hc⟩ : a⁻¹ * a' ∈ Set.range (connecting hp e (k + 1)) := by
    rw [← coe_ker_inclHom hp e k]
    exact Subsingleton.elim _ _
  obtain ⟨c₀, hc₀⟩ : (1 : π_ (k + 1) (Fibre p b) e) ∈ Set.range (connecting hp e (k + 1)) := by
    rw [← coe_ker_inclHom hp e k]
    exact (inclHom e k).ker.one_mem
  rw [← hc, ← hc₀, Subsingleton.elim c c₀]

omit hp in
/-- The bijection of `π_0` with the path components commutes with induced maps. -/
theorem pi0EquivZerothHomotopy_piMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (a : π_ 0 X x) :
    HomotopyGroup.pi0EquivZerothHomotopy (piMap f (y := f x) rfl 0 a) =
      pi0Map f (HomotopyGroup.pi0EquivZerothHomotopy a) := by
  induction a using Quotient.inductionOn
  rfl

/-- **Orbit and stabiliser on path components**: the components of the fibre inside the component
of `e`, counted with the image of `π_1(E, e)`, give the order of `π_1(B, b)`. -/
theorem card_zerothHomotopy_fibre_mul (e : Fibre p b) :
    Nat.card {C : ZerothHomotopy (Fibre p b) //
        pi0Map (fibreIncl p b) C = ZerothHomotopy.mk e.1} * Nat.card (projHom e 0).range =
      Nat.card (π_ 1 B b) := by
  rw [← card_range_connecting_mul hp e 0]
  refine congrArg (fun n => n * Nat.card (projHom e 0).range) (Nat.card_congr
    ((HomotopyGroup.pi0EquivZerothHomotopy (x := e)).subtypeEquiv fun a => ?_)).symm
  refine (mem_range_connecting hp e a).trans ?_
  refine ((HomotopyGroup.pi0EquivZerothHomotopy (x := e.1)).apply_eq_iff_eq).symm.trans ?_
  exact Eq.congr (pi0EquivZerothHomotopy_piMap (fibreIncl p b) e a) rfl

/-- A point whose image is joined to `b` is joined to a point of the fibre over `b`. -/
theorem exists_joined_fibre {x : E} (h : Joined (p x) b) :
    ∃ e : Fibre p b, Joined x e.1 := by
  obtain ⟨γ⟩ := h
  obtain ⟨G, hG0, hpG⟩ := hp 0 (ContinuousMap.const _ x) ⟨fun q => γ q.2, by fun_prop⟩
    (fun _ => γ.source)
  refine ⟨⟨G (0, 1), (DFunLike.congr_fun hpG (0, 1)).trans γ.target⟩, ⟨?_⟩⟩
  exact { toFun := fun t => G (0, t)
          continuous_toFun := by fun_prop
          source' := hG0 0
          target' := rfl }

/-- The image of a component is the component of `b` exactly when it meets the fibre over `b`. -/
theorem mem_range_pi0Map_fibreIncl (D : ZerothHomotopy E) :
    D ∈ Set.range (pi0Map (fibreIncl p b)) ↔ pi0Map p D = ZerothHomotopy.mk b := by
  constructor
  · rintro ⟨C, rfl⟩
    obtain ⟨e, rfl⟩ := ZerothHomotopy.mk_surjective C
    exact congrArg ZerothHomotopy.mk e.2
  · obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective D
    intro h
    obtain ⟨e, he⟩ := exists_joined_fibre hp (Quotient.exact h : Joined (p x) b)
    exact ⟨ZerothHomotopy.mk e, (Quotient.sound he).symm⟩

/-- The pullback of a Serre fibration along a map is a Serre fibration. -/
theorem isSerreFibration_pullback {B' : Type*} [TopologicalSpace B'] (f : C(B', B)) :
    IsSerreFibration (⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩ :
      C({z : B' × E // f z.1 = p z.2}, B')) := by
  intro n g H hH
  obtain ⟨G, hG0, hpG⟩ := hp n
    ⟨fun c => (g c).1.2, continuous_snd.comp (continuous_subtype_val.comp g.continuous)⟩
    (f.comp H) (fun c => (congrArg f (hH c)).trans (g c).2)
  refine ⟨⟨fun q => ⟨(H q, G q), (DFunLike.congr_fun hpG q).symm⟩,
    (H.continuous.prodMk G.continuous).subtype_mk _⟩, fun c => ?_, rfl⟩
  exact Subtype.ext (Prod.ext (hH c) (hG0 c))

end Fibration

end HomotopyFinite
