/-
The disks of a tangle in level position are moved to other levels.
-/
import Canon.Lemmas.Kirby.DiskValue.LevelRings
import Canon.Lemmas.Kirby.DiskValue.RingLevel
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnLevels

/-!
# Disks at other levels

Rings take the place of the disks of a framed tangle in level position.  The value of the ribbon
diagram does not change when a disk is moved to another level along strands.

## Main results

* `Kirby.exists_contents_of_ring`: the value of a diagram with a ring round all strands.
* `Kirby.IsInLevels.exists_isRinged_shift`: a disk is moved to another level.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue Kirby.DiskValue
open scoped ContDiff Topology

universe w v u

noncomputable section

namespace Kirby

variable {ι : Type} [Finite ι] {a c : ℕ} {T : FramedTangleB a c} {H x r : ι → ℝ} {i j : ι}

/-- **The box about two parallel disks.**  No other disk lies between the levels of two disks of the
same radius over each other, and the tangle does not meet the cylinder between their rims.  Then a
box about these two disks contains a ribbon diagram. -/
theorem IsInLevels.exists_box (h : IsInLevels T H x r) {V : Type u} [Category.{v} V]
    [MonoidalCategory V] [RightRigidCategory V] {X : V} (hX : Xᘁ = X) (hij : H i < H j)
    (hx : x i = x j) (hr : r i = r j) (hbetween : ∀ k, k ≠ i → k ≠ j → H k ∉ Icc (H i) (H j))
    (hwall : ∀ p ∈ T.carrier, p.2.2 ∈ Icc (H i) (H j) → |p.1 - x i| ≠ r i) :
    ∃ (p q : ℝ × ℝ × ℝ) (A B : Boundary V) (D : Diagram A B),
      (p.1 < q.1 ∧ p.2.1 < q.2.1 ∧ p.2.2 < q.2.2) ∧ cornerBox p q '' Icc 0 1 ⊆ openCube ∧
      A.IsCentred ∧ B.IsCentred ∧ D.graph.coupons = 0 ∧
      MeetsIn ((ribbons T X).map toCube) (cornerBox p q) D.figure ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (∀ k, k ≠ i → k ≠ j → Disjoint (levelBox (H k) (x k) (r k) ε '' Icc 0 1)
          (cornerBox p q '' Icc 0 1)) ∧ ∀ k, k = i ∨ k = j →
            levelBox (H k) (x k) (r k) ε '' Icc 0 1 ⊆ cornerBox p q '' openCube ∧
              ∀ z ∈ ((ribbons T X).map toCube).1, z.1 ∈ cornerBox p q '' Icc 0 1 → z.1.2.2 = H k →
                z.1 ∈ levelBox (H k) (x k) (r k) ε '' openCube := by
  have hv k := h.isVerticalAt (H k) (Or.inr (Or.inr ⟨k, rfl⟩))
  obtain ⟨δ₁, hδ₁, hvf₁, ho₁, -⟩ := exists_forall_isVerticalAt (hv i).1 (hv i).2
  obtain ⟨δ₂, hδ₂, hvf₂, ho₂, -⟩ := exists_forall_isVerticalAt (hv j).1 (hv j).2
  obtain ⟨hri, hxi, hxi'⟩ := h.radius_mem i
  have e1 (k : ι) : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      k ≠ i → k ≠ j → H k < H i - 2 * η ∨ H j + 2 * η < H k := by
    by_cases hk : k ≠ i ∧ k ≠ j
    · rcases not_and_or.1 (hbetween k hk.1 hk.2) with h1 | h1
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 (not_le.1 h1)))] with η hη _ _
        exact Or.inl (by linarith [hη.2])
      · filter_upwards [Ioo_mem_nhdsGT (half_pos (sub_pos.2 (not_le.1 h1)))] with η hη _ _
        exact Or.inr (by linarith [hη.2])
    · exact .of_forall fun η h1 h2 => absurd ⟨h1, h2⟩ hk
  obtain ⟨η, hη, hk, hT, h1, h2, h3, h4, h5, h6, h7⟩ : ∃ η > 0,
      (∀ k, k ≠ i → k ≠ j → H k < H i - 2 * η ∨ H j + 2 * η < H k) ∧
      (∀ p ∈ T.carrier, p.2.2 ∈ Icc (H i - η) (H j + η) → η < |(|p.1 - x i| - r i)|) ∧ η < δ₁ ∧
        η < δ₂ ∧ η < H i ∧ η < 1 - H j ∧ η < x i - r i ∧ η < 1 - (x i + r i) ∧ η < 1 - r i := by
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [eventually_all.2 e1, eventually_lt_abs_sub T.isCompact_carrier hwall,
      Ioo_mem_nhdsGT hδ₁, Ioo_mem_nhdsGT hδ₂, Ioo_mem_nhdsGT (h.level_mem i).1,
      Ioo_mem_nhdsGT (sub_pos.2 (h.level_mem j).2), Ioo_mem_nhdsGT (sub_pos.2 hxi),
      Ioo_mem_nhdsGT (sub_pos.2 hxi'), Ioo_mem_nhdsGT (sub_pos.2 hri.2)]
      with η h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h3.1, h1, h2, h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2⟩
  obtain ⟨m, hm, hmT⟩ := T.isCompact_carrier.exists_forall_le' (a := 0)
    (f := fun p => 1 - |p.2.1|) (by fun_prop) fun p hp => sub_pos.2 (mem_of_mem_carrier hp).2.1
  obtain ⟨d, hd, hd', hdT⟩ : ∃ d < 1, r i + η < d ∧ ∀ p ∈ T.carrier, |p.2.1| < d :=
    ⟨max (1 - m / 2) ((1 + (r i + η)) / 2), max_lt (by linarith) (by linarith),
      lt_max_of_lt_right (by linarith), fun p hp => lt_max_of_lt_left (by linarith [hmT p hp])⟩
  have hp₁ : (1 - d) / 2 < (1 + d) / 2 := by linarith [hri.1]
  have hp₂ : x i - (r i + η) < x i + (r i + η) := by linarith [hri.1]
  have hp₃ : H i - η < H j + η := by linarith
  obtain ⟨p, hp⟩ : ∃ p, p = ((1 - d) / 2, x i - (r i + η), H i - η) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ((1 + d) / 2, x i + (r i + η), H j + η) := ⟨_, rfl⟩
  have hpq : cornerBox p q '' Icc 0 1 = Icc p q := by
    subst hp hq
    exact image_cornerBox hp₁ hp₂ hp₃
  have hIcc : ∀ {z}, z ∈ Icc p q → (|z.1 - 1 / 2| ≤ d / 2 ∧ |z.2.1 - x i| ≤ r i + η) ∧
      z.2.2 ∈ Icc (H i - η) (H j + η) := by
    subst hp hq
    rintro z ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
    simp only at a1 a2 a3 b1 b2 b3
    exact ⟨⟨abs_sub_le_iff.2 ⟨by linarith, by linarith⟩,
      abs_sub_le_iff.2 ⟨by linarith, by linarith⟩⟩, a3, b3⟩
  obtain ⟨A, B, D, hA, hB, hD, -, hDT⟩ := exists_diagram_of_box (T := T) (p := p) (q := q) hX
    (by rwa [hp, hq]) (by rwa [hp, hq]) (by rwa [hp, hq]) (by rw [hp, hq]; ring)
    (by rw [hp]; exact (sub_pos.2 h3).le) (by rw [hq, h.height_eq]; linarith)
    (hvf₁ _ (by simpa [hp, abs_of_pos hη])).1 (hvf₂ _ (by simpa [hq, abs_of_pos hη])).1
    (hvf₁ _ (by simpa [hp, abs_of_pos hη])).2 (hvf₂ _ (by simpa [hq, abs_of_pos hη])).2
    fun y hy hy' => by
      have h8 := hT y hy (by rwa [hp, hq] at hy')
      have h9 : |r i + η| - r i = η := by rw [abs_of_pos (by linarith [hri.1]), add_sub_cancel_left]
      refine ⟨?_, ?_, fun _ => by rw [hp, hq]; linarith [hdT y hy]⟩ <;> rintro e <;>
        refine h8.ne' ?_ <;> rw [e]
      · rw [hp, sub_sub_cancel_left, abs_neg, h9, abs_of_pos hη]
      · rw [hq, add_sub_cancel_left, h9, abs_of_pos hη]
  refine ⟨p, q, A, B, D, ⟨by rwa [hp, hq], by rwa [hp, hq], by rwa [hp, hq]⟩, ?_, hA, hB, hD, hDT,
    ?_⟩
  · rw [hpq]
    intro z hz
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hIcc hz
    rw [abs_le] at a1 a2
    exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  · filter_upwards [Ioo_mem_nhdsGT hη] with ε hε
    have hrε (k) : 0 < r k + ε := add_pos (h.radius_mem k).1.1 hε.1
    refine ⟨fun k hki hkj => disjoint_left.2 fun z hz hz' => ?_, fun k hkij => ?_⟩
    · have h8 := abs_le.1 ((mem_image_levelBox (hrε k) hε.1).1 hz).2.2
      obtain ⟨h9, h10⟩ := (hIcc (hpq ▸ hz')).2
      rcases hk k hki hkj with h11 | h11 <;> linarith [hε.2]
    obtain ⟨hxk, hrk, hHk⟩ : x k = x i ∧ r k = r i ∧ H k ∈ Icc (H i) (H j) := by
      rcases hkij with rfl | rfl
      exacts [⟨rfl, rfl, le_rfl, hij.le⟩, ⟨hx.symm, hr.symm, hij.le, le_rfl⟩]
    rw [hxk, hrk]
    constructor
    · intro z hz
      obtain ⟨h8, h9, h10⟩ := (mem_image_levelBox (hrk ▸ hrε k) hε.1).1 hz
      rw [abs_le] at h8 h9 h10
      refine mem_image_cornerBox_openCube ?_ ?_ ?_ <;> rw [hp, hq]
      · constructor <;> simp only <;> linarith [hε.2]
      · constructor <;> simp only <;> linarith [hε.2]
      · constructor <;> simp only <;> linarith [hε.2, hHk.1, hHk.2]
    · rintro _ ⟨y, hy, rfl⟩ hz e
      obtain ⟨⟨-, h8⟩, h9⟩ := hIcc (hpq ▸ hz)
      have h10 := hT y.1 (T.image_fst_orientedCarrier.subset ⟨_, hy.1, rfl⟩) h9
      have h11 : y.1.2.1 = 0 := by
        rcases hkij with rfl | rfl
        exacts [(ho₁ _ hy.1 (by simpa [show y.1.2.2 = H k from e])).1,
          (ho₂ _ hy.1 (by simpa [show y.1.2.2 = H k from e])).1]
      have h12 : |y.1.1 - x i| < r i := by
        have h13 : |y.1.1 - x i| ≤ r i + η := h8
        rcases lt_abs.1 h10 with h14 | h14 <;> linarith
      rw [abs_lt] at h12
      refine mem_image_cornerBox_openCube ?_ ?_ ?_
      · simp only [toCube, h11]
        constructor <;> linarith [hri.1, hε.1]
      · constructor <;> simp only [toCube] <;> linarith [hε.1]
      · rw [e]
        constructor <;> simp only <;> linarith [hε.1]

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

/-- **A ring in a box.**  Rings take the place of disks of a diagram of strands, and a box contains
just one of these.  At the level of this disk, all strands in the box run through the disk.  So the
value of the contents of the box is composed with the ring round its bottom. -/
theorem exists_contents_of_ring {E : Enlargement.{w} kirbyRings} {A B P Q : Boundary E.Obj}
    {D : Diagram A B} {C : Diagram P Q} {p q : ℝ × ℝ × ℝ}
    (hpq : p.1 < q.1 ∧ p.2.1 < q.2.1 ∧ p.2.2 < q.2.2) (hP : P.IsCentred) (hQ : Q.IsCentred)
    (hC0 : C.graph.coupons = 0) (hC : MeetsIn D.figure (cornerBox p q) C.figure) {κ : Type*}
    {Δ : Set (ℝ × ℝ × ℝ)} {Ω : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Z : κ → Boundary E.Obj}
    {F : ∀ k, Diagram (Z k) (Z k)} {R : Figure E.Obj}
    (hR : R = outside (⋃ k, Ω k '' Icc 0 1) D.figure ⊔ ⨆ k, (F k).figure.map (Ω k)) (k : κ)
    (hΩ : IsWindow D.figure Δ (Ω k) (Z k))
    (hF : (F k).presentedVal (E.isRibbon_twistIso isRibbon_twist) hΩ.isCentred hΩ.isCentred =
      E.rings.ring (Z k).evalObj) (hin : Ω k '' Icc 0 1 ⊆ cornerBox p q '' openCube)
    (hne : ∀ m, m ≠ k → Disjoint (Ω m '' Icc 0 1) (cornerBox p q '' Icc 0 1))
    (hoff : ∀ z ∈ D.figure.1, z.1 ∈ cornerBox p q '' Icc 0 1 →
      z.1.2.2 = (Ω k middle).2.2 → z.1 ∈ Ω k '' openCube) :
    ∃ G : Diagram P Q, MeetsIn R (cornerBox p q) G.figure ∧
      G.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP hQ = E.rings.ring P.evalObj ≫
        C.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP hQ := by
  have hbi := injective_cornerBox hpq.1 hpq.2.1 hpq.2.2
  obtain ⟨ψ, Δ', hψ, hψw⟩ := hΩ.exists_inner hpq.1 hpq.2.1 hpq.2.2 hC fun x hx => hin ⟨x, hx, rfl⟩
  obtain ⟨G, hG⟩ := exists_replaced hψw.contDiff hψw.injOn hψw.mem_openCube hψw.det_pos C
    (Z k).cylinderDiagram (F k) (by
      rw [Boundary.figure_cylinderDiagram]
      exact hψw.meetsIn) fun c q hq => hψw.fderiv_plaque_pos (F k) c hq
  replace hG : G.figure = outside (ψ '' Icc 0 1) C.figure ⊔ (F k).figure.map ψ := hG
  have hC2 : C.figure.2 = ∅ :=
    have : IsEmpty (Fin C.graph.coupons) := hC0 ▸ Fin.isEmpty
    range_eq_empty _
  refine ⟨G, ?_, hψw.presentedVal_eq_ring_comp hP hQ hC2 (fun z hz e => ?_) ?_ ?_ hF⟩
  · rw [hG]
    exact meetsIn_of_figure_eq hR k hC hψ hne hbi.injOn
      (fun x hx => openCube_subset_Icc (hψw.mem_openCube x hx))
      ((contDiff_cornerBox p q).differentiable (by simp)) (hψw.contDiff.differentiable (by simp))
      C.mem_Icc_of_mem_figure
  · have h1 := hC.1.superset (mem_image_of_mem _ hz)
    obtain ⟨u, hu, hu'⟩ := hoff _ h1.1 h1.2 (by
      rw [← hψ]
      simp only [cornerBox, Function.comp_apply, Prod.snd_add, Prod.snd_mul, e])
    rw [← hψ] at hu'
    exact ⟨u, hu, hbi hu'⟩
  · rw [hG, outside_outside_sup]
  · rw [hG]
    exact meetsIn_outside_sup _ _ _

/-- The case in which the disk `i` is lower than the disk `j`. -/
theorem IsInLevels.exists_isRinged_pair (h : IsInLevels T H x r) (E : Enlargement.{w} kirbyRings)
    (hij : H i < H j) (hx : x i = x j) (hr : r i = r j)
    (hbetween : ∀ k, k ≠ i → k ≠ j → H k ∉ Icc (H i) (H j))
    (hwall : ∀ p ∈ T.carrier, p.2.2 ∈ Icc (H i) (H j) → |p.1 - x i| ≠ r i) :
    ∃ (A B : Boundary E.Obj) (hA : A.IsCentred) (hB : B.IsCentred) (D R R' : Diagram A B),
      framedPoints D.figure = pushPair toCube '' halfPlanes T ∧
      IsRinged D R ((fun k => toCube '' levelDisk (H k) (x k) (r k)) '' {j}ᶜ) ∧
      IsRinged D R' ((fun k => toCube '' levelDisk (H k) (x k) (r k)) '' {i}ᶜ) ∧
      R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
        R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  obtain ⟨A, B, D, hA, hB, h0, hc, hD, hf⟩ := exists_diagram (X := (⟨strand⟩ : E.Obj)) rfl
    h.width_eq h.height_eq fun z hz => h.isVerticalAt z (hz.imp_right Or.inl)
  obtain ⟨p, q, P, Q, C, hpq, hbox, hP, hQ, hC0, hC, he⟩ := h.exists_box
    (X := (⟨strand⟩ : E.Obj)) rfl hij hx hr hbetween hwall
  obtain ⟨ε, ⟨hw, hd⟩, hoff, hin⟩ := ((h.eventually_windows (⟨strand⟩ : E.Obj)).and he).exists
  choose Z hZ using hw
  rw [← hD] at hZ hC hin
  obtain ⟨F, hF, hR⟩ := exists_ringed hA hB h0 hc hZ hd
  obtain ⟨R, hR₁, hR₂⟩ := hR {j}ᶜ
  obtain ⟨R', hR'₁, hR'₂⟩ := hR {i}ᶜ
  refine ⟨A, B, hA, hB, D, R, R', hf, hR₁, hR'₁, ?_⟩
  have key (k l : ι) (hk : k = i ∨ k = j) (hl : l = i ∨ l = j) (hkl : k ≠ l) {R : Diagram A B}
      (hR : R.figure = outside (⋃ k : ({l}ᶜ : Set ι), levelBox (H k) (x k) (r k) ε '' Icc 0 1)
        D.figure ⊔ ⨆ k : ({l}ᶜ : Set ι), (F k).figure.map (levelBox (H k) (x k) (r k) ε)) :
      ∃ G : Diagram P Q, MeetsIn R.figure (cornerBox p q) G.figure ∧
        G.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP hQ = E.rings.ring P.evalObj ≫
          C.presentedVal (E.isRibbon_twistIso isRibbon_twist) hP hQ := by
    have hne (m : ({l}ᶜ : Set ι)) (hm : m ≠ ⟨k, hkl⟩) :
        Disjoint (levelBox (H m) (x m) (r m) ε '' Icc 0 1) (cornerBox p q '' Icc 0 1) := by
      have hmk : m.1 ≠ k := fun e => hm (Subtype.ext e)
      have hml : m.1 ≠ l := m.2
      refine hoff m ?_ ?_
      · rcases hk with rfl | rfl
        exacts [hmk, (hl.resolve_right hkl.symm) ▸ hml]
      · rcases hk with rfl | rfl
        exacts [(hl.resolve_left hkl.symm) ▸ hml, hmk]
    exact exists_contents_of_ring (κ := ({l}ᶜ : Set ι)) (Z := fun m => Z m) (F := fun m => F m)
      (Ω := fun m => levelBox (H m) (x m) (r m) ε) hpq hP hQ hC0 hC hR ⟨k, hkl⟩ (hZ k) (hF k)
      (hin k hk).1 hne fun z hz hz' e =>
        (hin k hk).2 z hz hz' (by simpa [levelBox_apply, middle] using e)
  obtain ⟨G, hG, hGv⟩ := key i j (Or.inl rfl) (Or.inr rfl) (fun e => hij.ne (congrArg H e)) hR₂
  obtain ⟨G', hG', hGv'⟩ := key j i (Or.inr rfl) (Or.inl rfl) (fun e => hij.ne' (congrArg H e)) hR'₂
  have hout : outside (cornerBox p q '' Icc 0 1) R.figure =
      outside (cornerBox p q '' Icc 0 1) R'.figure :=
    outside_eq_of_figure_eq (φ := fun k => levelBox (H k) (x k) (r k) ε) (F := F) hR₂ hR'₂
      fun k hk => by
        have h1 : ¬(k = i ∨ k = j) := fun h =>
          hk ((hin k h).1.trans (image_mono openCube_subset_Icc))
        rw [not_or] at h1
        exact ⟨fun _ => h1.1, fun _ => h1.2⟩
  have hsub {S S' : Figure E.Obj} (e : outside (cornerBox p q '' Icc 0 1) S =
      outside (cornerBox p q '' Icc 0 1) S') :
      (∀ z ∈ S.1, z.1 ∉ cornerBox p q '' Icc 0 1 → z ∈ S'.1) ∧
        ∀ w ∈ S.2, Disjoint (range w.1) (cornerBox p q '' Icc 0 1) → w ∈ S'.2 :=
    ⟨fun z hz h => ((congrArg Prod.fst e).subset ⟨hz, h⟩).1,
      fun w hw h => ((congrArg Prod.snd e).subset ⟨hw, h⟩).1⟩
  exact Diagram.presentedVal_eq_of_spaceCube (E.isRibbon_twistIso isRibbon_twist)
    (contDiff_cornerBox p q) (injective_cornerBox hpq.1 hpq.2.1 hpq.2.2).injOn (fun x hx =>
      have h := hbox ⟨x, hx, rfl⟩
      ⟨h.1, h.2.1.le, h.2.2.le⟩) (fun x _ => det_cornerBox hpq.1 hpq.2.1 hpq.2.2 x) hA hB hP hQ
    ![R, R'] ![G, G'] (Fin.forall_fin_two.2 ⟨hG, hG'⟩) (Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨(hsub rfl).1, (hsub hout).1⟩,
        Fin.forall_fin_two.2 ⟨(hsub hout.symm).1, (hsub rfl).1⟩⟩) (Fin.forall_fin_two.2
      ⟨Fin.forall_fin_two.2 ⟨(hsub rfl).2, (hsub hout).2⟩,
        Fin.forall_fin_two.2 ⟨(hsub hout.symm).2, (hsub rfl).2⟩⟩) (hGv.trans hGv'.symm)

/-- **A disk at another level.**  Two disks of the same radius lie over each other, no other disk
lies between their levels, and the tangle does not meet the cylinder between their rims.  Then rings
in place of one of them and of all the other disks give the same value as rings in place of the
other one and of all the other disks. -/
theorem IsInLevels.exists_isRinged_shift (h : IsInLevels T H x r) (E : Enlargement.{w} kirbyRings)
    (hij : i ≠ j) (hx : x i = x j) (hr : r i = r j)
    (hbetween : ∀ k, k ≠ i → k ≠ j → H k ∉ uIcc (H i) (H j))
    (hwall : ∀ p ∈ T.carrier, p.2.2 ∈ uIcc (H i) (H j) → |p.1 - x j| ≠ r j) :
    ∃ (A B : Boundary E.Obj) (hA : A.IsCentred) (hB : B.IsCentred) (D R R' : Diagram A B),
      framedPoints D.figure = pushPair toCube '' halfPlanes T ∧
      IsRinged D R ((fun k => toCube '' levelDisk (H k) (x k) (r k)) '' {j}ᶜ) ∧
      IsRinged D R' ((fun k => toCube '' levelDisk (H k) (x k) (r k)) '' {i}ᶜ) ∧
      R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
        R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  rcases (h.injective.ne hij).lt_or_gt with h1 | h1
  · rw [uIcc_of_lt h1] at hbetween hwall
    exact h.exists_isRinged_pair E h1 hx hr hbetween (by rwa [hx, hr])
  · rw [uIcc_of_gt h1] at hbetween hwall
    obtain ⟨A, B, hA, hB, D, R, R', hD, hR, hR', e⟩ := h.exists_isRinged_pair E h1 hx.symm hr.symm
      (fun k hj hi => hbetween k hi hj) hwall
    exact ⟨A, B, hA, hB, D, R', R, hD, hR', hR, e.symm⟩

end Kirby

end
