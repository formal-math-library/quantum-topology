/-
The layers of the classes of configurations by the size of the trivial sublinks.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Generation
import Canon.Lemmas.LinkHomotopy.Decide.Residual

/-!
# The layers

`filt p m` consists of the classes all of whose sublinks on at most `m` strands are trivial.  The
layers are central, and over points of a circle their coordinates in free abelian groups are seen
by normal subgroups of finite index.

## Main definitions and results

* `LinkHomotopy.filt`, `LinkHomotopy.layerCoord`.
* `LinkHomotopy.filt_zero`, `LinkHomotopy.filt_self`, `LinkHomotopy.retract_mem_filt`.
* `LinkHomotopy.commute_layer`, `LinkHomotopy.exists_brunnianCoord`.
-/

open Set Function
open scoped unitInterval
open DiscStringLink (openDisc centres IsEscapeArc)

noncomputable section

namespace LinkHomotopy

variable {n m : ℕ}

/-- The classes all of whose sublinks on at most `m` strands are trivial. -/
def filt (p : Fin n ↪ openDisc) (m : ℕ) : Subgroup (ConfigClass p) :=
  ⨅ f : Σ l : Fin (m + 1), (Fin l ↪ Fin n), (restrictHom (p := p) f.2).ker

/-- Membership in a term of the filtration. -/
theorem mem_filt {p : Fin n ↪ openDisc} {x : ConfigClass p} :
    x ∈ filt p m ↔ ∀ l ≤ m, ∀ f : Fin l ↪ Fin n, restrictHom f x = 1 := by
  simp only [filt, Subgroup.mem_iInf, MonoidHom.mem_ker, Sigma.forall]
  exact ⟨fun h l hl f => h ⟨l, Nat.lt_succ_of_le hl⟩ f,
    fun h l f => h l (Nat.le_of_lt_succ l.2) f⟩

/-- The terms are normal. -/
instance filt_normal (p : Fin n ↪ openDisc) (m : ℕ) : (filt p m).Normal :=
  Subgroup.normal_iInf_normal fun _ => inferInstance

/-- Sublinks on no strands are trivial. -/
theorem filt_zero (p : Fin n ↪ openDisc) : filt p 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => mem_filt.2 fun l hl f => ?_
  obtain rfl := Nat.le_zero.1 hl
  exact configClass_eq_one_of_isEmpty _ _

/-- The last term is trivial. -/
theorem filt_self (p : Fin n ↪ openDisc) : filt p n = ⊥ := by
  refine eq_bot_iff.2 fun x hx => Subgroup.mem_bot.2 ?_
  have h := mem_filt.1 hx n le_rfl (Equiv.refl (Fin n)).toEmbedding
  exact restrictHom_equiv_injective (Equiv.refl (Fin n)) (h.trans (map_one _).symm)

/-- The filtration decreases. -/
theorem filt_succ_le (p : Fin n ↪ openDisc) (m : ℕ) : filt p (m + 1) ≤ filt p m :=
  fun _ hx => mem_filt.2 fun l hl f => mem_filt.1 hx l (hl.trans (Nat.le_succ m)) f

/-- Restrictions of a member are Brunnian one step further. -/
theorem isBrunnian_restrictHom {p : Fin n ↪ openDisc} {x : ConfigClass p} (hx : x ∈ filt p m)
    (f : Fin (m + 1) ↪ Fin n) : IsBrunnian (restrictHom f x) := fun i => by
  rw [restrictHom_restrictHom]
  exact mem_filt.1 hx m le_rfl _

/-- The retractions keep the filtration. -/
theorem retract_mem_filt {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}
    (hα : IsEscapeArc p i α) {x : ConfigClass p} (hx : x ∈ filt p m) :
    retract hα x ∈ filt p m := by
  refine mem_filt.2 fun l hl f => ?_
  by_cases hi : i ∈ range f
  · obtain ⟨j, hj⟩ := hi
    cases l with
    | zero => exact j.elim0
    | succ l =>
      exact restrictHom_retract_eq_one hα hj
        (mem_filt.1 hx l ((Nat.le_succ l).trans hl) _)
  · rw [restrictHom_retract_of_notMem hα hi]
    exact mem_filt.1 hx l hl f

/-- **The layers are central.** -/
theorem commute_layer {p : Fin n ↪ openDisc} (hp : OnCircle p) (g : ConfigClass p)
    {z : ConfigClass p} (hz : z ∈ filt p m) : g * z * g⁻¹ * z⁻¹ ∈ filt p (m + 1) := by
  refine mem_filt.2 fun l hl f => ?_
  rcases Nat.lt_or_ge m l with h | h
  · obtain rfl : l = m + 1 := le_antisymm hl h
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      (commute_brunnian (hp.trans f) (isBrunnian_restrictHom hz f) (restrictHom f g)).eq,
      mul_inv_cancel_right, mul_inv_cancel]
  · have h0 := mem_filt.1 hz l h f
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, h0, mul_one, mul_inv_cancel, inv_one, mul_one]

/-- The subgroup of Brunnian classes. -/
def brunnian (p : Fin (m + 1) ↪ openDisc) : Subgroup (ConfigClass p) :=
  ⨅ i : Fin (m + 1), (restrictHom (p := p) i.succAboveEmb).ker

/-- Membership. -/
theorem mem_brunnian {p : Fin (m + 1) ↪ openDisc} {x : ConfigClass p} :
    x ∈ brunnian p ↔ IsBrunnian x := by
  simp [brunnian, IsBrunnian]

/-- The retraction is idempotent. -/
theorem retract_retract {p : Fin (n + 1) ↪ openDisc} {i : Fin (n + 1)} {α : C(I, ℂ)}
    (hα : IsEscapeArc p i α) (x : ConfigClass p) : retract hα (retract hα x) = retract hα x := by
  show insertHom hα (restrictHom i.succAboveEmb (retract hα x)) = _
  rw [restrictHom_succAboveEmb_retract]
  rfl

/-- Coordinates of the Brunnian classes that are seen modulo any number by normal subgroups of
finite index. -/
theorem exists_brunnianCoord {p : Fin (m + 1) ↪ openDisc} (hp : OnCircle p) :
    ∃ c : brunnian p →* Multiplicative (CoordIndex (Fin m) → ℤ), Injective c ∧
      ∀ t : ℕ, t ≠ 0 → ∃ M : Subgroup (ConfigClass p), M.Normal ∧ M.FiniteIndex ∧
        ∀ z : brunnian p, (z : ConfigClass p) ∈ M →
          ∃ w : CoordIndex (Fin m) → ℤ, (c z).toAdd = t • w := by
  obtain ⟨Φ, hΦ, hker, hgen⟩ := exists_genHom hp
  have hex : ∀ z : brunnian p, ∃ w, Φ w = z := fun z =>
    (hker _).1 (mem_brunnian.1 z.2 (Fin.last m))
  cases m with
  | zero =>
    have h1 : ∀ z : brunnian p, z = 1 := fun z => by
      obtain ⟨w, hw⟩ := hex z
      obtain ⟨g, rfl⟩ := ReducedFreeGroup.exists_mk_eq w
      refine Subtype.ext ?_
      rw [← hw, Subsingleton.elim g 1, map_one, map_one]
      rfl
    exact ⟨1, fun a b _ => (h1 a).trans (h1 b).symm,
      fun t _ => ⟨⊤, inferInstance, inferInstance, fun z _ => ⟨0, by simp⟩⟩⟩
  | succ m =>
    choose w hw using hex
    have hmem : ∀ z, w z ∈ FreeGroup.reducedNormal (0 : Fin (m + 1)) := fun z =>
      mem_reducedNormal_of_restrictHom hp hΦ hgen (by rw [hw]; exact mem_brunnian.1 z.2 _)
    let u : brunnian p →* FreeGroup.reducedNormal (0 : Fin (m + 1)) :=
      { toFun := fun z => ⟨w z, hmem z⟩
        map_one' := Subtype.ext (hΦ ((hw 1).trans (map_one Φ).symm))
        map_mul' := fun a b => Subtype.ext (hΦ (by
          rw [Subgroup.coe_mul, map_mul, hw, hw, hw, Subgroup.coe_mul])) }
    have hu : Injective u := fun a b h => Subtype.ext (by
      rw [← hw a, ← hw b]
      exact congrArg (fun v => Φ v.1) h)
    refine ⟨(normalCoord 0).comp u, (normalCoord_injective 0).comp hu, fun t ht => ?_⟩
    obtain ⟨C, hCn, hCf, hC, hCt⟩ := exists_endoStable_dvd (Fin (m + 1)) ht
    let e := retract (hp.isEscapeArc_radialArc (Fin.last (m + 1)))
    have hek : ∀ x, e x = 1 ↔ x ∈ range Φ := fun x => by
      rw [← hker]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [← restrictHom_succAboveEmb_retract (hp.isEscapeArc_radialArc (Fin.last (m + 1))) x,
          show retract _ x = 1 from h, map_one]
      · show insertHom (hp.isEscapeArc_radialArc (Fin.last (m + 1))) (restrictHom _ x) = 1
        rw [h, map_one]
    have : (C.map Φ).Normal := ⟨by
      rintro _ ⟨c, hc, rfl⟩ g
      have hconj : ∀ v, ∃ v', Φ v' = g * Φ v * g⁻¹ := fun v => (hek _).1 (by
        rw [map_mul, map_mul, map_inv, (hek _).2 ⟨v, rfl⟩, mul_one, mul_inv_cancel])
      choose ψ hψ using hconj
      let ψ' : ReducedFreeGroup (Fin (m + 1)) →* ReducedFreeGroup (Fin (m + 1)) :=
        MonoidHom.mk' ψ fun a b => hΦ (by rw [map_mul, hψ, hψ, hψ, map_mul]; group)
      exact ⟨ψ c, hC ψ' hc, hψ c⟩⟩
    have hfin : ((QuotientGroup.mk' (C.map Φ)) '' (e.ker : Set (ConfigClass p))).Finite := by
      let θ := QuotientGroup.lift C ((QuotientGroup.mk' (C.map Φ)).comp Φ) fun c hc =>
        MonoidHom.mem_ker.2 ((QuotientGroup.eq_one_iff _).2 ⟨c, hc, rfl⟩)
      refine (Set.finite_range θ).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨v, rfl⟩ := (hek x).1 hx
      exact ⟨v, rfl⟩
    obtain ⟨M, hMn, hMf, hM⟩ :=
      exists_normal_finiteIndex_inf_le e (retract_retract _) (C.map Φ) hfin
    refine ⟨M, hMn, hMf, fun z hz => ?_⟩
    obtain ⟨v, hv, hvz⟩ := hM ⟨hz, show e z = 1 from (hek _).2 ⟨w z, hw z⟩⟩
    obtain ⟨g, rfl⟩ := ReducedFreeGroup.exists_mk_eq v
    have hd := fun i : CoordIndex (Fin (m + 1)) => hCt g hv i.1 i.2.1 i.2.2
    choose k hk using hd
    refine ⟨k, funext fun i => ?_⟩
    have he : u z = ⟨_, hΦ (hvz.trans (hw z).symm) ▸ hmem z⟩ :=
      Subtype.ext (hΦ (hvz.trans (hw z).symm)).symm
    rw [MonoidHom.comp_apply, he, normalCoord_mk, hk, Pi.smul_apply, nsmul_eq_mul]

/-- The coordinates of a layer: the Brunnian coordinates of all sublinks on one strand more. -/
theorem exists_layerCoord {p : Fin n ↪ openDisc} (hp : OnCircle p) (m : ℕ) :
    ∃ c : filt p m →* Multiplicative ((Σ _ : Fin (m + 1) ↪ Fin n, CoordIndex (Fin m)) → ℤ),
      (∀ z, c z = 1 ↔ (z : ConfigClass p) ∈ filt p (m + 1)) ∧
      ∀ t : ℕ, t ≠ 0 → ∃ M : Subgroup (ConfigClass p), M.Normal ∧ M.FiniteIndex ∧
        ∀ z : filt p m, (z : ConfigClass p) ∈ M →
          ∃ w : (Σ _ : Fin (m + 1) ↪ Fin n, CoordIndex (Fin m)) → ℤ,
            (c z).toAdd = t • w := by
  choose c hc hres using fun f : Fin (m + 1) ↪ Fin n => exists_brunnianCoord (hp.trans f)
  let r : ∀ f : Fin (m + 1) ↪ Fin n, filt p m →* brunnian (f.trans p) := fun f =>
    ((restrictHom f).comp (filt p m).subtype).codRestrict _ fun z =>
      mem_brunnian.2 (isBrunnian_restrictHom z.2 f)
  let C : filt p m →* Multiplicative ((Σ _ : Fin (m + 1) ↪ Fin n, CoordIndex (Fin m)) → ℤ) :=
    { toFun := fun z => Multiplicative.ofAdd fun i => (c i.1 (r i.1 z)).toAdd i.2
      map_one' := by simp; rfl
      map_mul' := fun a b => congrArg Multiplicative.ofAdd (funext fun i => by simp) }
  refine ⟨C, fun z => ⟨fun h => mem_filt.2 fun l hl f => ?_, fun h => ?_⟩, fun t ht => ?_⟩
  · rcases Nat.lt_or_ge m l with hml | hml
    · obtain rfl : l = m + 1 := le_antisymm hl hml
      have h1 : c f (r f z) = 1 := Multiplicative.toAdd.injective <| funext fun i =>
        congrFun (congrArg Multiplicative.toAdd h) ⟨f, i⟩
      exact congrArg Subtype.val (hc f (h1.trans (map_one _).symm))
    · exact mem_filt.1 z.2 l hml f
  · refine Multiplicative.toAdd.injective (funext fun i => ?_)
    have h1 : r i.1 z = 1 := Subtype.ext (mem_filt.1 h _ le_rfl i.1)
    show (c i.1 (r i.1 z)).toAdd i.2 = 0
    rw [h1, map_one]
    rfl
  · choose M hMn hMf hM using fun f => hres f t ht
    refine ⟨⨅ f, (M f).comap (restrictHom f), ?_, ?_, fun z hz => ?_⟩
    · exact Subgroup.normal_iInf_normal fun f => (hMn f).comap _
    · refine Subgroup.finiteIndex_iInf fun f => ?_
      have := hMn f
      have := hMf f
      rw [← QuotientGroup.ker_mk' (M f), MonoidHom.comap_ker]
      infer_instance
    · choose w hw using fun f => hM f (r f z) (Subgroup.mem_iInf.1 hz f)
      exact ⟨fun i => w i.1 i.2, funext fun i => congrFun (hw i.1) i.2⟩

end LinkHomotopy

end
