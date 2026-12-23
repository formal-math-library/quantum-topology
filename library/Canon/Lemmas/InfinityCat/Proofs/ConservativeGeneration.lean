import Canon.InfinityCat.UnitTransformation
import Canon.Lemmas.InfinityCat.PresentableAlgebras.OverObjects
import Canon.Lemmas.InfinityCat.Proofs.SequentialLegs
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# A jointly conservative family with free objects generates

Let `G i : D ⟶ E i` be a jointly conservative family of maps of quasicategories that preserve
sequential colimits, let `D` have pushouts and sequential colimits and the `E i` sequential
colimits, and let every family of objects `x i` have a free object `d`: edges `x i ⟶ G i d`
composition with which identifies the morphisms `d ⟶ y` of the homotopy category with the families
of morphisms `x i ⟶ G i y`.  Then the free objects generate `D` under pushouts and sequential
colimits.  For an object `F` one starts with the free object on the family `G i F`, whose images
map to `G i F` with sections `σ i`; step by step the adjuncts of the identity and of the
idempotent `G i a ≫ σ i`, for the approximation `a`, are pushed out and the sequence follows the
first leg, so that in each `E i` it factors through the constant one at `G i F` and has it as
colimit.  For a single map with universal arrows at all objects this replaces the bar resolution in
the monadicity theorem (Lurie, *Higher algebra*, Proposition 4.7.3.14) when the map preserves
sequential colimits and pushouts exist.

## Main results

* `InfinityCat.isIso_homMk_of_split_sequence`: colimits of sequences split through one object.
* `InfinityCat.mem_of_bijective_of_jointlyConservative`: generation, for a family.
* `InfinityCat.mem_of_isUniversalArrow_of_conservative`: generation by the free objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls component)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

variable {D E : SSet.{u}} [Quasicategory D] [Quasicategory E] {G : D ⟶ E}

omit [Quasicategory D] [Quasicategory E] in
/-- A composite of classes of edges only depends on their simplices. -/
theorem homMk_comp_congr {a a' b b' c c' : E _⦋0⦌} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : Edge a b} {g : Edge b c} {k : Edge a c} {f' : Edge a' b'} {g' : Edge b' c'}
    {k' : Edge a' c'} (hf : f.edge = f'.edge) (hg : g.edge = g'.edge) (hk : k.edge = k'.edge)
    (h : HomotopyCategory.homMk f.toTruncated ≫ HomotopyCategory.homMk g.toTruncated =
      HomotopyCategory.homMk k.toTruncated) :
    HomotopyCategory.homMk f'.toTruncated ≫ HomotopyCategory.homMk g'.toTruncated =
      HomotopyCategory.homMk k'.toTruncated := by
  subst ha hb hc
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hg
  obtain rfl := Edge.ext hk
  exact h

omit [Quasicategory D] [Quasicategory E] in
/-- If a leg `l` is a split epimorphism followed by an invertible morphism, a morphism that
carries it to that split epimorphism is invertible. -/
theorem isIso_of_leg {a a' m m' x : E _⦋0⦌} (ha : a = a') (hm : m = m') {f : Edge a m}
    {f' : Edge a' m'} (hf : f.edge = f'.edge) {l : Edge a x} {l' : Edge a' x}
    (hl : l.edge = l'.edge)
    {w : HomotopyCategory.mk (V := (truncation 2).obj E) m ⟶ HomotopyCategory.mk x} (hw : IsIso w)
    (hlw : HomotopyCategory.homMk l.toTruncated = HomotopyCategory.homMk f.toTruncated ≫ w)
    (σ : Edge m' a') (φ : Edge x m')
    (hσ : HomotopyCategory.homMk σ.toTruncated ≫ HomotopyCategory.homMk f'.toTruncated = 𝟙 _)
    (hlφ : HomotopyCategory.homMk l'.toTruncated ≫ HomotopyCategory.homMk φ.toTruncated =
      HomotopyCategory.homMk f'.toTruncated) :
    IsIso (HomotopyCategory.homMk φ.toTruncated) := by
  subst ha hm
  obtain rfl := Edge.ext hf
  obtain rfl := Edge.ext hl
  have h := congrArg (fun z => HomotopyCategory.homMk σ.toTruncated ≫ z) hlφ
  simp only [hlw, Category.assoc, reassoc_of% hσ, hσ] at h
  rw [IsIso.eq_inv_of_hom_inv_id h]
  infer_instance

omit [Quasicategory D] in
/-- **A split sequence.**  If every step of a sequence is a morphism to `F` followed by a section
of the next such morphism, a morphism from the colimit to `F` that restricts to the first one is
invertible. -/
theorem isIso_homMk_of_split_sequence (hE : HasColimitsOfShape natNerve.{u} E)
    {h : natNerve.{u} ⊗ Δ[1] ⟶ E} {d : natNerve.{u} ⟶ E} {x F : E _⦋0⦌}
    (hh : IsColimitCocone h x) (h₀ : ι₀ ≫ h = d) (h₁ : ι₁ ≫ h = SSet.const x)
    (f : ∀ n, Edge (d.app _ (natVertex n)) F) (σ : ∀ n, Edge F (d.app _ (natVertex n)))
    (hσ : ∀ n, HomotopyCategory.homMk (σ n).toTruncated ≫
      HomotopyCategory.homMk (f n).toTruncated = 𝟙 _)
    (hd : ∀ n, HomotopyCategory.homMk (f n).toTruncated ≫
      HomotopyCategory.homMk (σ (n + 1)).toTruncated =
        HomotopyCategory.homMk ((natEdge (Nat.le_succ n)).map d).toTruncated)
    (φ : Edge x F)
    (hφ : HomotopyCategory.homMk ((component h h₀ h₁ (natVertex 0)).ofEq rfl
      (const_app_vertex x _)).toTruncated ≫ HomotopyCategory.homMk φ.toTruncated =
        HomotopyCategory.homMk (f 0).toTruncated) :
    IsIso (HomotopyCategory.homMk φ.toTruncated) := by
  obtain ⟨m, b, hmb, hm, hb, harr⟩ := exists_interleaving_arrows d natVertex
    (fun n => natEdge (Nat.le_succ n)) (fun _ => F) f (fun n => σ (n + 1))
    fun n => ((TwoCells.nonempty_compStruct_iff _ _ _).2 (hd n)).some
  have hm' : m = 𝟙 _ := by
    refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun s =>
      natNerve_ext fun l => ?_)
    have e := NatTrans.naturality_apply m (SimplexCategory.const ⦋0⦌ k.unop l).op s
    have ev : natNerve.{u}.map (SimplexCategory.const ⦋0⦌ k.unop l).op s =
        natVertex (s.obj l).down := natNerve_ext fun r => by fin_cases r; rfl
    rw [ev, hm] at e
    exact (congrArg (fun z : natNerve.{u} _⦋0⦌ => z.obj 0) e).symm
  rw [hm', Category.id_comp] at hmb
  have hev : ∀ n, b.app _ (natVertex (2 * n)) = d.app _ (natVertex n) := fun n =>
    (congrArg (b.app _) (natNerve_ext fun l => by fin_cases l; rfl :
      natVertex (2 * n) = (nerveMap evens).app _ (natVertex n))).trans
      (congrArg (fun ψ : natNerve.{u} ⟶ E => ψ.app _ (natVertex n)) hmb)
  -- the odd part is invertible
  have hid : ∀ {p q : E _⦋0⦌} (hp : F = p) (hq : F = q),
      IsIso (HomotopyCategory.homMk ((Edge.id F).ofEq hp hq).toTruncated) := by
    rintro p q rfl rfl
    have e : HomotopyCategory.homMk ((Edge.id F).ofEq rfl rfl).toTruncated = 𝟙 _ :=
      (congrArg (fun z : Edge F F => HomotopyCategory.homMk z.toTruncated)
        (Edge.ext rfl)).trans (HomotopyCategory.homMk_id _)
    exact e.symm ▸ (IsIso.id _ :
      IsIso (𝟙 (HomotopyCategory.mk (V := (truncation 2).obj E) F)))
  have hodd : ∀ n, IsIso (HomotopyCategory.homMk
      ((natEdge (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)).map b).toTruncated) := fun n => by
    let e₁ := (natEdge (Nat.le_succ (2 * n + 1))).map b
    let e₂ := (natEdge (Nat.le_succ (2 * (n + 1)))).map b
    have hs : Edge.CompStruct e₁ e₂
        ((natEdge (show 2 * n + 1 ≤ 2 * (n + 1) + 1 by omega)).map b) :=
      (natCompStruct (Nat.le_succ (2 * n + 1)) (Nat.le_succ (2 * (n + 1)))).map b
    have e := homMk_comp_congr (hb n).symm (hev (n + 1)).symm (hb (n + 1)).symm (f' := e₁)
      (g' := e₂) (k' := (Edge.id F).ofEq (hb n).symm (hb (n + 1)).symm)
      (harr n).2.symm (harr (n + 1)).1.symm rfl
      ((hσ (n + 1)).trans (HomotopyCategory.homMk_id _).symm)
    rw [← HomotopyCategory.homMk_comp_homMk hs.toTruncated]
    refine (congrArg (fun z => IsIso z) e).mpr ?_
    exact hid _ _
  obtain ⟨w, hw, hwl⟩ := exists_isIso_evens_leg hE b hodd hh (h₀.trans hmb.symm) h₁
  exact isIso_of_leg (hev 0) (hb 0) (f := (natEdge (Nat.zero_le 1)).map b) (f' := f 0) (harr 0).1
    (l' := (component h h₀ h₁ (natVertex 0)).ofEq rfl (const_app_vertex x _)) rfl hw hwl (σ 0) φ
    (hσ 0) hφ

section Family

variable {ι : Type*} {E : ι → SSet.{u}} [∀ i, Quasicategory (E i)]

/-- An approximation `c ⟶ F` by generated objects, split after every `G i`. -/
structure SplitApproximation (G : ∀ i, D ⟶ E i) (P : Set (D _⦋0⦌)) (F : D _⦋0⦌) where
  /-- The approximating object. -/
  obj : D _⦋0⦌
  /-- It is generated. -/
  mem : obj ∈ P
  /-- The approximation. -/
  map : Edge obj F
  /-- The sections of its images. -/
  section_ : ∀ i, Edge ((G i).app _ F) ((G i).app _ obj)
  /-- The sections are sections. -/
  section_comp : ∀ i, HomotopyCategory.homMk (section_ i).toTruncated ≫
    HomotopyCategory.homMk (map.map (G i)).toTruncated = 𝟙 _

variable {G : ∀ i, D ⟶ E i} {P : Set (D _⦋0⦌)} {F : D _⦋0⦌}

/-- **One step.**  An approximation is improved to one through which the identity and the
composite with the section agree after every `G i`: push out the free object on the images of the
approximating object along the adjuncts of the identities and of these idempotent composites. -/
theorem SplitApproximation.exists_next
    (hfree : ∀ x : ∀ i, (E i) _⦋0⦌, ∃ d ∈ P, ∃ e : ∀ i, Edge (x i) ((G i).app _ d),
      ∀ y : D _⦋0⦌, Function.Bijective fun (g : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶
          HomotopyCategory.mk y) i =>
        HomotopyCategory.homMk (e i).toTruncated ≫
          (mapHomotopyCategory ((truncation 2).map (G i))).map g)
    (hD : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D)
    (hcol : ∀ (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), IsColimitCocone h x →
      (∀ v, (ι₀ ≫ h).app _ v ∈ P) → x ∈ P)
    (A : SplitApproximation G P F) :
    ∃ (B : SplitApproximation G P F) (t : Edge A.obj B.obj),
      Nonempty (Edge.CompStruct t B.map A.map) ∧ ∀ i,
      HomotopyCategory.homMk (t.map (G i)).toTruncated =
        HomotopyCategory.homMk (A.map.map (G i)).toTruncated ≫
          HomotopyCategory.homMk (B.section_ i).toTruncated := by
  let H := fun i => mapHomotopyCategory ((truncation 2).map (G i))
  obtain ⟨dx, hdx, ex, hex⟩ := hfree fun i => (G i).app _ A.obj
  obtain ⟨r₀, hr⟩ := (hex A.obj).2 fun i => 𝟙 _
  obtain ⟨r, rfl⟩ := TwoCells.exists_homMk_eq r₀
  obtain ⟨q₀, hq⟩ := (hex A.obj).2 fun i =>
    HomotopyCategory.homMk (A.map.map (G i)).toTruncated ≫
      HomotopyCategory.homMk (A.section_ i).toTruncated
  obtain ⟨q, rfl⟩ := TwoCells.exists_homMk_eq q₀
  obtain ⟨h, c, j₀, t₀, hh, hv, hsq, huniv⟩ := exists_weakPushout hD r q
  obtain ⟨j, rfl⟩ := TwoCells.exists_homMk_eq j₀
  obtain ⟨t, rfl⟩ := TwoCells.exists_homMk_eq t₀
  have hr' : ∀ i, HomotopyCategory.homMk (ex i).toTruncated ≫
      (H i).map (HomotopyCategory.homMk r.toTruncated) = 𝟙 _ := congrFun hr
  have hq' : ∀ i, HomotopyCategory.homMk (ex i).toTruncated ≫
      (H i).map (HomotopyCategory.homMk q.toTruncated) =
        HomotopyCategory.homMk (A.map.map (G i)).toTruncated ≫
          HomotopyCategory.homMk (A.section_ i).toTruncated := congrFun hq
  have hmap : ∀ i {a b : D _⦋0⦌} (f : Edge a b),
      (H i).map (HomotopyCategory.homMk f.toTruncated) =
        HomotopyCategory.homMk (f.map (G i)).toTruncated :=
    fun i _ _ f => Truncated.mapHomotopyCategory_homMk _ _
  -- the composites with an edge out of `A.obj`
  have hpush₁ : ∀ i {d : D _⦋0⦌} (g : Edge A.obj d), HomotopyCategory.homMk (ex i).toTruncated ≫
      (H i).map (HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk g.toTruncated) =
        HomotopyCategory.homMk (g.map (G i)).toTruncated := fun i _ g =>
    (congrArg (HomotopyCategory.homMk (ex i).toTruncated ≫ ·) ((H i).map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg₂ (· ≫ ·) (hr' i) (hmap i g)).trans (Category.id_comp _)))
  have hpush₂ : ∀ i {d : D _⦋0⦌} (g : Edge A.obj d), HomotopyCategory.homMk (ex i).toTruncated ≫
      (H i).map (HomotopyCategory.homMk q.toTruncated ≫ HomotopyCategory.homMk g.toTruncated) =
        HomotopyCategory.homMk (A.map.map (G i)).toTruncated ≫
          HomotopyCategory.homMk (A.section_ i).toTruncated ≫
            HomotopyCategory.homMk (g.map (G i)).toTruncated := fun i _ g =>
    (congrArg (HomotopyCategory.homMk (ex i).toTruncated ≫ ·) ((H i).map_comp _ _)).trans
      ((Category.assoc _ _ _).symm.trans
      ((congrArg₂ (· ≫ ·) (hq' i) (hmap i g)).trans (Category.assoc _ _ _)))
  have hcomm : HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk A.map.toTruncated =
      HomotopyCategory.homMk q.toTruncated ≫ HomotopyCategory.homMk A.map.toTruncated :=
    (hex F).1 (funext fun i => (hpush₁ i A.map).trans
      (((congrArg (HomotopyCategory.homMk (A.map.map (G i)).toTruncated ≫ ·)
        (A.section_comp i)).trans (Category.comp_id _)).symm.trans (hpush₂ i A.map).symm))
  obtain ⟨b₀, hb, hb'⟩ := huniv F _ _ hcomm
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq b₀
  have htb : ∀ i, HomotopyCategory.homMk (t.map (G i)).toTruncated ≫
      HomotopyCategory.homMk (b.map (G i)).toTruncated =
      HomotopyCategory.homMk (A.map.map (G i)).toTruncated := fun i =>
    ((congrArg₂ (· ≫ ·) (hmap i t) (hmap i b)).symm.trans ((H i).map_comp _ _).symm).trans
      ((congrArg (H i).map hb').trans (hmap i _))
  choose σ hσ using fun i =>
    TwoCells.exists_homMk_eq (HomotopyCategory.homMk (A.section_ i).toTruncated ≫
      HomotopyCategory.homMk (t.map (G i)).toTruncated)
  have hmem : c ∈ P := hcol h c hh fun v => by
    rcases hv v with e | e | e <;> rw [e]
    exacts [hdx, A.mem, A.mem]
  refine ⟨⟨c, hmem, b, σ, fun i => ?_⟩, j, (TwoCells.nonempty_compStruct_iff j b A.map).2 hb,
    fun i => ?_⟩
  · exact (congrArg (· ≫ _) (hσ i)).trans ((Category.assoc _ _ _).trans
      ((congrArg (HomotopyCategory.homMk (A.section_ i).toTruncated ≫ ·) (htb i)).trans
        (A.section_comp i)))
  · -- after `G i` the first leg factors through the image of the approximation
    exact ((hpush₁ i j).symm.trans ((congrArg
      (fun z => HomotopyCategory.homMk (ex i).toTruncated ≫ (H i).map z) hsq).trans
        (hpush₂ i t))).trans
      (congrArg (HomotopyCategory.homMk (A.map.map (G i)).toTruncated ≫ ·) (hσ i).symm)

open overObjects in
/-- **Generation by free objects, for a family.**  Let a family of maps out of `D` be jointly
conservative, preserve sequential colimits and let every family of objects of the targets have a
free object in `P`, where `D` has pushouts and sequential colimits and the targets have sequential
colimits.  If `P` is closed under these colimits and under invertible morphisms, it is
everything. -/
theorem mem_of_bijective_of_jointlyConservative
    (hfree : ∀ x : ∀ i, (E i) _⦋0⦌, ∃ d ∈ P, ∃ e : ∀ i, Edge (x i) ((G i).app _ d),
      ∀ y : D _⦋0⦌, Function.Bijective fun (g : HomotopyCategory.mk (V := (truncation 2).obj D) d ⟶
          HomotopyCategory.mk y) i =>
        HomotopyCategory.homMk (e i).toTruncated ≫
          (mapHomotopyCategory ((truncation 2).map (G i))).map g)
    (hD : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D)
    (hDseq : HasColimitsOfShape natNerve.{u} D)
    (hEseq : ∀ i, HasColimitsOfShape natNerve.{u} (E i))
    (hG : ∀ i, PreservesColimitsOfShape natNerve.{u} (G i))
    (hcons : ∀ {a b : D _⦋0⦌} (f : Edge a b),
      (∀ i, IsIso (HomotopyCategory.homMk (f.map (G i)).toTruncated)) →
        IsIso (HomotopyCategory.homMk f.toTruncated))
    (hcol : ∀ (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), IsColimitCocone h x →
      (∀ v, (ι₀ ≫ h).app _ v ∈ P) → x ∈ P)
    (hcolseq : ∀ (h : natNerve.{u} ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), IsColimitCocone h x →
      (∀ v, (ι₀ ≫ h).app _ v ∈ P) → x ∈ P)
    (hrep : ∀ {a b : D _⦋0⦌} (f : Edge a b),
      IsIso (HomotopyCategory.homMk f.toTruncated) → a ∈ P → b ∈ P)
    (F : D _⦋0⦌) : F ∈ P := by
  let H := fun i => mapHomotopyCategory ((truncation 2).map (G i))
  -- the sequence of approximations
  obtain ⟨d₀, hd₀, e₀, he₀⟩ := hfree fun i => (G i).app _ F
  obtain ⟨a₀', ha₀⟩ := (he₀ F).2 fun i => 𝟙 _
  obtain ⟨a₀, rfl⟩ := TwoCells.exists_homMk_eq a₀'
  have first : ∀ i, HomotopyCategory.homMk (e₀ i).toTruncated ≫
      HomotopyCategory.homMk (a₀.map (G i)).toTruncated = 𝟙 _ := fun i => by
    have ha : (H i).map (HomotopyCategory.homMk a₀.toTruncated) =
        HomotopyCategory.homMk (a₀.map (G i)).toTruncated :=
      Truncated.mapHomotopyCategory_homMk _ _
    exact (congrArg (HomotopyCategory.homMk (e₀ i).toTruncated ≫ ·) ha).symm.trans (congrFun ha₀ i)
  choose next t hcomp hfact using
    SplitApproximation.exists_next (G := G) (P := P) (F := F) hfree hD hcol
  let A : ℕ → SplitApproximation G P F := fun n =>
    Nat.rec ⟨d₀, hd₀, a₀, e₀, first⟩ (fun _ B => next B) n
  -- the sequence as a diagram in the objects over `F`
  have : Quasicategory (overObjects (𝟙 D) F) := quasicategory_overObjects _ _
  have hpt : ∀ n, ι₀ ≫ snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (A n).map.edge =
      SSet.const (A n).obj := fun n => by
    rw [ι₀_snd_assoc, const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans (A n).map.src_eq)
  have hpt' : ∀ n, ι₁ ≫ snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (A n).map.edge = SSet.const F :=
    fun n => by
      rw [ι₁_snd_assoc, const_comp]
      exact congrArg SSet.const ((yonedaEquiv_symm_app_one _).trans (A n).map.tgt_eq)
  let over : ℕ → (Δ[0] ⟶ overObjects (𝟙 D) F) := fun n =>
    overObjects.mk (SSet.const (A n).obj) (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm (A n).map.edge)
      ((hpt n).trans (Category.comp_id _).symm) (hpt' n)
  let x : ℕ → (overObjects (𝟙 D) F) _⦋0⦌ := fun n => SSet.yonedaEquiv (over n)
  have hx : ∀ n, (overObjects.base (𝟙 D) F).app _ (x n) = (A n).obj := fun n => by
    rw [← SSet.yonedaEquiv_comp, overObjects.mk_base, yonedaEquiv_const]
  have hedge : ∀ n, ∃ e : Edge (x n) (x (n + 1)),
      (overObjects.base (𝟙 D) F).app _ e.edge = (t (A n)).edge := fun n => by
    obtain ⟨σ⟩ := hcomp (A n)
    obtain ⟨Q, Q₀, Q₁, Qd, Qs, Qt⟩ := exists_edgeCocone σ
    let f : Δ[1] ⟶ overObjects (𝟙 D) F :=
      overObjects.mk (SSet.yonedaEquiv.symm (t (A n)).edge) Q (Q₀.trans (Category.comp_id _).symm)
        Q₁
    have face : ∀ (i : Fin 2) (j : Fin 2) (m : ℕ) (_ : i.succAbove 0 = j)
        (_ : (SSet.yonedaEquiv.symm (t (A n)).edge).app _ (stdSimplex.obj₀Equiv.symm j) =
          (A m).obj)
        (_ : SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) ≫ Q) =
          (A m).map.edge),
        (overObjects (𝟙 D) F).δ i (SSet.yonedaEquiv f) = x m := by
      intro i j m hij hobj hmap
      have hδ : SSet.stdSimplex.δ i =
          (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
        subst hij
        refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
        refine SSet.stdSimplex.ext _ _ fun l => ?_
        exact congrArg i.succAbove (Subsingleton.elim (α := Fin 1) _ 0)
      refine (yonedaEquiv_δ_comp i f).symm.trans (congrArg SSet.yonedaEquiv ?_)
      rw [hδ]
      refine overObjects.hom_ext ?_ ?_
      · rw [Category.assoc, overObjects.mk_base, overObjects.mk_base, const_comp, hobj]
      · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, overObjects.homotopy_mk]
        have e : (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1] =
            snd Δ[0] Δ[1] ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 _) := by
          ext : 1 <;> simp
        rw [e, Category.assoc]
        refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
        rw [hmap, Equiv.apply_symm_apply]
    refine ⟨Edge.mk (SSet.yonedaEquiv f)
      (face 1 0 n rfl ((yonedaEquiv_symm_app_zero _).trans (t (A n)).src_eq) Qs)
      (face 0 1 (n + 1) rfl ((yonedaEquiv_symm_app_one _).trans (t (A n)).tgt_eq) Qt), ?_⟩
    change (overObjects.base (𝟙 D) F).app _ (SSet.yonedaEquiv f) = _
    rw [← SSet.yonedaEquiv_comp, overObjects.mk_base, Equiv.apply_symm_apply]
  choose e he using hedge
  obtain ⟨m, b, hmb, hm, hb, harr⟩ := exists_interleaving_arrows (𝟙 _) x e x
    (fun n => Edge.id (x n)) e fun n => Edge.CompStruct.idComp (e n)
  -- the colimit of the sequence
  let d : natNerve.{u} ⟶ D := m ≫ overObjects.base (𝟙 D) F
  have hd : ∀ n, d.app _ (natVertex n) = (A n).obj := fun n =>
    (congrArg ((overObjects.base (𝟙 D) F).app _) (hm n)).trans (hx n)
  -- its edges
  have hdt : ∀ n, HomotopyCategory.homMk
      (((natEdge (Nat.le_succ n)).map d).ofEq (hd n) (hd (n + 1))).toTruncated =
        HomotopyCategory.homMk (t (A n)).toTruncated := fun n => by
    have hbd : nerveMap evens ≫ b ≫ overObjects.base (𝟙 D) F = d :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ overObjects.base (𝟙 D) F) (hmb.trans (Category.comp_id m)))
    have hb₀ : ∀ k, (b ≫ overObjects.base (𝟙 D) F).app _ (natVertex (2 * k)) = (A k).obj :=
      fun k => (congrArg ((b ≫ overObjects.base (𝟙 D) F).app _)
        (natNerve_ext fun l => by fin_cases l; rfl :
          natVertex (2 * k) = (nerveMap evens).app _ (natVertex k))).trans
        ((congrArg (fun ψ : natNerve.{u} ⟶ D => ψ.app _ (natVertex k)) hbd).trans (hd k))
    have hb₁ : (b ≫ overObjects.base (𝟙 D) F).app _ (natVertex (2 * n + 1)) = (A n).obj :=
      (congrArg ((overObjects.base (𝟙 D) F).app _) (hb n)).trans (hx n)
    have key := homMk_comp_congr (f' := Edge.id (A n).obj) (g' := t (A n))
      (k' := ((natEdge (Nat.le_succ n)).map d).ofEq (hd n) (hd (n + 1)))
      (hb₀ n) hb₁ (hb₀ (n + 1)) ?_ ?_ ?_
      (HomotopyCategory.homMk_comp_homMk ((natCompStruct (Nat.le_succ (2 * n))
        (Nat.le_succ (2 * n + 1))).map (b ≫ overObjects.base (𝟙 D) F)).toTruncated)
    · exact key.symm.trans ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
        (Category.id_comp _))
    · refine ((congrArg ((overObjects.base (𝟙 D) F).app _) (harr n).1).trans ?_)
      exact (NatTrans.naturality_apply (overObjects.base (𝟙 D) F) _ (x n)).trans
        (congrArg (D.σ 0) (hx n))
    · exact (congrArg ((overObjects.base (𝟙 D) F).app _) (harr n).2).trans (he n)
    · refine Eq.trans ?_ (congrArg (fun ψ : natNerve.{u} ⟶ D => ψ.app _ (natArrow (Nat.le_succ n)))
        hbd)
      exact congrArg ((b ≫ overObjects.base (𝟙 D) F).app _)
        (natNerve_ext fun l => by fin_cases l <;> rfl)
  obtain ⟨h, C, h₀, hh⟩ := hDseq d
  obtain ⟨h₁, -⟩ := id hh
  have hC : C ∈ P := hcolseq h C hh fun v => by
    have ev : v = natVertex (v.obj 0).down := natNerve_ext fun l => by fin_cases l; rfl
    rw [h₀, ev, hd]
    exact (A _).mem
  let c := overObjects.homotopy m
  have c₀ : ι₀ ≫ c = d := (overObjects.ι₀_homotopy m).trans (Category.comp_id _)
  have c₁ : ι₁ ≫ c = SSet.const F := overObjects.ι₁_homotopy m
  obtain ⟨φ, hφ⟩ := hh.exists_cls_comp_constCls_eq h₀ h₁ (cls c c₀ c₁)
  refine hrep φ (hcons φ fun i => ?_) hC
  -- its first leg
  have hl₀ : HomotopyCategory.homMk ((component h h₀ h₁ (natVertex 0)).ofEq rfl
      (const_app_vertex C _)).toTruncated ≫ HomotopyCategory.homMk φ.toTruncated =
        HomotopyCategory.homMk ((A 0).map.ofEq (hd 0).symm rfl).toTruncated :=
    homMk_leg_comp h h₀ h₁ c c₀ c₁ hφ (natVertex 0) ((A 0).map.ofEq (hd 0).symm rfl) (by
      change SSet.yonedaEquiv (lift (SSet.const (natVertex 0)) (𝟙 Δ[1]) ≫
        overObjects.homotopy m) = _
      have e' : lift (SSet.const (natVertex.{u} 0)) (𝟙 (Δ[1] : SSet.{u})) =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 _) ≫
            SSet.yonedaEquiv.symm (natVertex 0) ▷ Δ[1] := by
        rw [lift_whiskerRight, SSet.yonedaEquiv_symm_zero, const_comp, const_app_vertex]
      rw [e', Category.assoc, ← overObjects.homotopy_comp]
      have e'' : SSet.yonedaEquiv.symm (natVertex 0) ≫ m = over 0 := SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hm])
      rw [e'', overObjects.homotopy_mk, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      rfl)
  -- after `G i` the sequence splits through `G i F`
  have hd' : ∀ n, (d ≫ G i).app _ (natVertex n) = (G i).app _ (A n).obj := fun n =>
    congrArg ((G i).app _) (hd n)
  obtain ⟨hGh₁, -⟩ := id (hG i h C hh)
  have hGh₀ : ι₀ ≫ h ≫ G i = d ≫ G i := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ G i) h₀)
  refine isIso_homMk_of_split_sequence (hEseq i) (hG i h C hh) hGh₀ hGh₁
    (fun n => ((A n).map.map (G i)).ofEq (hd' n).symm rfl)
    (fun n => ((A n).section_ i).ofEq rfl (hd' n).symm) (fun n => ?_) (fun n => ?_)
    (φ.map (G i)) ?_
  · exact (homMk_comp_congr rfl (hd' n).symm rfl (k' := Edge.id _) rfl rfl rfl
      (((A n).section_comp i).trans (HomotopyCategory.homMk_id _).symm)).trans
        (HomotopyCategory.homMk_id _)
  · refine homMk_comp_congr (hd' n).symm rfl (hd' (n + 1)).symm
      (k := (((natEdge (Nat.le_succ n)).map d).ofEq (hd n) (hd (n + 1))).map (G i)) rfl rfl rfl
      ((hfact (A n) i).symm.trans ?_)
    exact ((Truncated.mapHomotopyCategory_homMk _ _).symm.trans
      ((congrArg (H i).map (hdt n).symm).trans (Truncated.mapHomotopyCategory_homMk _ _)))
  · have hl := congrArg (H i).map hl₀
    rw [(H i).map_comp] at hl
    refine homMk_comp_congr rfl rfl rfl ?_ rfl rfl
      (((congrArg₂ (· ≫ ·) (Truncated.mapHomotopyCategory_homMk _ _)
        (Truncated.mapHomotopyCategory_homMk _ _)).symm.trans hl).trans
        (Truncated.mapHomotopyCategory_homMk _ _))
    refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))
    exact (SSet.yonedaEquiv_comp _ _).symm

end Family

/-- **Generation by free objects.**  If a conservative map of quasicategories has universal
arrows at all objects and preserves sequential colimits, the source has pushouts and sequential
colimits and the target sequential colimits, then a set of objects of
the source that contains the free ones and is closed under these colimits and under invertible
morphisms is everything. -/
theorem mem_of_isUniversalArrow_of_conservative {P : Set (D _⦋0⦌)}
    (hL : ∀ x : E _⦋0⦌, ∃ (d : D _⦋0⦌) (e : Edge x (G.app _ d)), IsUniversalArrow G e)
    (hD : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) D)
    (hDseq : HasColimitsOfShape natNerve.{u} D) (hEseq : HasColimitsOfShape natNerve.{u} E)
    (hG : PreservesColimitsOfShape natNerve.{u} G)
    (hcons : ∀ {a b : D _⦋0⦌} (f : Edge a b),
      IsIso (HomotopyCategory.homMk (f.map G).toTruncated) →
        IsIso (HomotopyCategory.homMk f.toTruncated))
    (hfree : ∀ (x : E _⦋0⦌) (d : D _⦋0⦌) (e : Edge x (G.app _ d)), IsUniversalArrow G e → d ∈ P)
    (hcol : ∀ (h : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), IsColimitCocone h x →
      (∀ v, (ι₀ ≫ h).app _ v ∈ P) → x ∈ P)
    (hcolseq : ∀ (h : natNerve.{u} ⊗ Δ[1] ⟶ D) (x : D _⦋0⦌), IsColimitCocone h x →
      (∀ v, (ι₀ ≫ h).app _ v ∈ P) → x ∈ P)
    (hrep : ∀ {a b : D _⦋0⦌} (f : Edge a b),
      IsIso (HomotopyCategory.homMk f.toTruncated) → a ∈ P → b ∈ P)
    (F : D _⦋0⦌) : F ∈ P :=
  mem_of_bijective_of_jointlyConservative (ι := Unit) (E := fun _ => E) (G := fun _ => G)
    (fun x => by
      obtain ⟨d, e, he⟩ := hL (x ())
      refine ⟨d, hfree _ d e he, fun _ => e, fun y => ⟨fun g₁ g₂ h => ?_, fun f => ?_⟩⟩
      · exact (he.bijective_homMk y).1 (congrFun h ())
      · obtain ⟨g, hg⟩ := (he.bijective_homMk y).2 (f ())
        exact ⟨g, funext fun _ => hg⟩)
    hD hDseq (fun _ => hEseq) (fun _ => hG) (fun f hf => hcons f (hf ())) hcol hcolseq hrep F

end InfinityCat
