import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.InfinityCat.SupSquare
import Canon.Lemmas.InfinityCat.Straightening.FibrewiseBijective

/-!
# Extending a coCartesian fibration along a monomorphism

Let `p : E ⟶ A` and `c : C ⟶ B` be coCartesian fibrations, `i : A ⟶ B` a monomorphism and
`w : E ⟶ C` a map over `i` that preserves coCartesian edges and is bijective on the simplices over
each vertex of `A`.  Then `p` extends to a coCartesian fibration over `B`, to which maps into `C`
lift, relative to prescribed lifts to `E`.

The simplices of `E` with a vertical equivalence in `C` from their image form a trivial fibration
over the part of `C` above `A`; its pushforward is a trivial fibration over `C`, and the extension
is a retract of it, by a vertical homotopy extended from the end `0`.

## Main results

* `InfinityCat.Straightening.isCoCartesianFibration_comp_of_rlp`: a coCartesian fibration after
  a trivial fibration is one.
* `InfinityCat.Straightening.exists_extension_along`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty

namespace InfinityCat.Straightening

open LeftStraighten VerticalEquivalence

variable {E A B C : SSet.{u}} {p : E ⟶ A} {c : C ⟶ B}

/-- A coCartesian fibration after a trivial fibration is a coCartesian fibration. -/
theorem isCoCartesianFibration_comp_of_rlp {X : SSet.{u}} {φ : X ⟶ C}
    (hφ : (monomorphisms SSet.{u}).rlp φ) (hc : IsCoCartesianFibration c) :
    IsCoCartesianFibration (φ ≫ c) := by
  have hi : InnerFibration φ :=
    ⟨fun _ _ i hi ↦ hφ i (by
      induction hi with | intro k h₀ hn => exact monomorphisms.infer_property _)⟩
  refine ⟨⟨(innerFibrations).comp_mem _ _ hi.mem hc.1.mem⟩, fun x f hxf ↦ ?_⟩
  obtain ⟨e, he₁, hef, he⟩ := hc.2 (φ.app _ x) f hxf
  have hmono : Mono (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) :=
    mono_of_mono_fac (stdSimplex.δ_comp_σ_succ.{u} (i := (0 : Fin 1)))
  obtain ⟨l, hl₀, hl⟩ := exists_lift_of_rlp_mono hφ (stdSimplex.δ (1 : Fin 2))
    (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm e) (by
      rw [SSet.yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, he₁])
  refine ⟨SSet.yonedaEquiv l, ?_, ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, hl₀]
  · rw [← SSet.yonedaEquiv_comp, reassoc_of% hl, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hef]
  · rw [isCoCartesianEdge_comp_iff_of_rlp hφ, ← SSet.yonedaEquiv_comp, hl, Equiv.apply_symm_apply]
    exact he

/-- **Extension of a coCartesian fibration along a monomorphism.** -/
theorem exists_extension_along (hp : IsCoCartesianFibration p) (hc : IsCoCartesianFibration c)
    (i : A ⟶ B) [Mono i] (w : E ⟶ C) (hw : w ≫ c = p ≫ i)
    (hwc : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge c (w.app _ e))
    (hbij : ∀ (v : A _⦋0⦌) (n : ℕ) (s : Δ[n] ⟶ C), s ≫ c = SSet.const (i.app _ v) →
      ∃! x : Δ[n] ⟶ E, x ≫ p = SSet.const v ∧ x ≫ w = s) :
    ∃ (E' : SSet.{u}) (π : E' ⟶ B) (j : E ⟶ E'), IsCoCartesianFibration π ∧ j ≫ π = p ≫ i ∧
      (∀ d, Function.Injective (j.app d)) ∧
      (∀ {d} (t : E'.obj d) (a : A.obj d), π.app d t = i.app d a →
        ∃ x, p.app d x = a ∧ j.app d x = t) ∧
      ∀ {K L : SSet.{u}} (k : L ⟶ K) [Mono k] (κ : K ⟶ C) (l₀ : L ⟶ E), l₀ ≫ w = k ≫ κ →
        ∃ l : K ⟶ E', l ≫ π = κ ≫ c ∧ k ≫ l = l₀ ≫ j ∧
          ∀ z : K _⦋1⦌, IsCoCartesianEdge c (κ.app _ z) → IsCoCartesianEdge π (l.app _ z) := by
  let D : C.Subcomplex := (Subcomplex.range i).preimage c
  let α : (D : SSet.{u}) ⟶ A :=
    Subcomplex.lift (D.ι ≫ c) (by rintro d _ ⟨x, rfl⟩; exact x.2) ≫ inv (Subcomplex.toRange i)
  have hα : α ≫ i = D.ι ≫ c := by
    conv_lhs => arg 2; rw [← Subcomplex.toRange_ι i]
    simp only [α, Category.assoc, IsIso.inv_hom_id_assoc]
    exact Subcomplex.lift_ι _ _
  let P := pullback w (source c)
  let pr : P ⟶ E := pullback.fst w (source c)
  let path : P ⟶ VerticalEquivalence c := pullback.snd w (source c)
  have hpath : pr ≫ w = path ≫ source c := pullback.condition
  have hpr : (monomorphisms SSet.{u}).rlp pr :=
    MorphismProperty.pullback_fst _ _ (rlp_monomorphisms_source hc)
  have hproj : path ≫ proj c = pr ≫ p ≫ i := by
    rw [← source_comp, ← reassoc_of% hpath, hw]
  let q : P ⟶ (D : SSet.{u}) := Subcomplex.lift (path ≫ target c) (by
    rintro d _ ⟨x, rfl⟩
    refine ⟨p.app d (pr.app d x), ?_⟩
    exact (congrArg (fun φ : P ⟶ B ↦ φ.app d x) (by
      rw [Category.assoc, target_comp, hproj] : (path ≫ target c) ≫ c = pr ≫ p ≫ i)).symm)
  have hq : q ≫ D.ι = path ≫ target c := Subcomplex.lift_ι _ _
  have hqc : q ≫ D.ι ≫ c = pr ≫ p ≫ i := by rw [reassoc_of% hq, target_comp, hproj]
  have hqα : q ≫ α = pr ≫ p := by
    rw [← cancel_mono i, Category.assoc, hα, hqc, Category.assoc]
  have hqtriv : (monomorphisms SSet.{u}).rlp q := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {top bot} sq ↦ ?_⟩
    obtain ⟨x, h', hxu, hxp, hh, hs, ht⟩ := exists_lift_verticalEquivalence hp hc hw hwc hbij n
      (bot ≫ α) (top ≫ pr) (by rw [Category.assoc, ← hqα, reassoc_of% sq.w]) (bot ≫ D.ι)
      (by rw [Category.assoc, Category.assoc, hα]) (top ≫ path)
      (by rw [Category.assoc, ← hpath, Category.assoc])
      (by rw [Category.assoc, ← hq, reassoc_of% sq.w])
    refine ⟨⟨⟨pullback.lift x h' hs.symm, ?_, ?_⟩⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hxu]
      · rw [Category.assoc, pullback.lift_snd, hh]
    · rw [← cancel_mono D.ι, Category.assoc, hq]
      simp only [path, pullback.lift_snd_assoc]
      exact ht
  let Q := pushforward q
  have hQ : (monomorphisms SSet.{u}).rlp Q.proj := rlp_monomorphisms_pushforward hqtriv
  have hQB : IsCoCartesianFibration (Q.proj ≫ c) := isCoCartesianFibration_comp_of_rlp hQ hc
  -- the section and the vertical deformation onto it
  let s : E ⟶ P := pullback.lift (𝟙 E) (w ≫ refl hc) (by simp)
  have hs : s ≫ pr = 𝟙 E := pullback.lift_fst _ _ _
  have hsq : s ≫ q ≫ D.ι = w := by
    rw [hq]
    simp only [s, path, pullback.lift_snd_assoc, Category.assoc, refl_target, Category.comp_id]
  obtain ⟨H, hH, hH₀, hH₁, hHs⟩ := exists_contraction_of_section hpr hs
  have hmove : ∀ k, IsCoCartesianEdge (Q.proj ≫ c)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ move H hHs)) := by
    intro k
    rw [isCoCartesianEdge_comp_iff_of_rlp hQ, ← SSet.yonedaEquiv_comp]
    by_cases hk : k.1.1 ∈ D.obj (op ⦋0⦌)
    · rw [component_move_of_mem k hk]
      simp only [Category.assoc]
      rw [pushforwardIncl_proj, hq]
      generalize k.1.2.val (𝟙 _) _ = y
      let ε := lift (SSet.const y) (𝟙 Δ[1]) ≫ H ≫ path
      rw [show lift (SSet.const y) (𝟙 Δ[1]) ≫ H ≫ path ≫ target c = ε ≫ target c by
        simp only [ε, Category.assoc], SSet.yonedaEquiv_comp, ← isCoCartesianEdge_source_iff hc,
        ← SSet.yonedaEquiv_comp]
      have : ε ≫ source c = SSet.const (w.app _ (pr.app _ y)) := by
        simp only [ε, Category.assoc]
        rw [← hpath, reassoc_of% hH, lift_fst_assoc, SSet.const_comp]
        rfl
      rw [this, yonedaEquiv_const_edge]
      exact isCoCartesianEdge_degenerateEdge hc _
    · rw [component_move_of_notMem k hk, SSet.const_comp, yonedaEquiv_const_edge]
      exact isCoCartesianEdge_degenerateEdge hc _
  obtain ⟨R, hR, hRu, hR₀, hRc⟩ := hQB.exists_coCartesian_homotopy_of_mono (moveDomain q s).ι
    (𝟙 _) (fst Q.total Δ[1] ≫ Q.proj ≫ c) (move H hHs)
    (by rw [Category.id_comp, ι₀_fst_assoc])
    (move_comp (by rw [hqc, reassoc_of% hH]))
    (by rw [Category.comp_id, ι₀_move hH₀]) hmove
  obtain ⟨r, hr, hre⟩ := exists_retraction_sectionPart hH₁ rfl R hR hRu
  have hrB : r ≫ (sectionPart q s).ι ≫ Q.proj ≫ c = Q.proj ≫ c := by
    rw [reassoc_of% hr, hR, ι₁_fst_assoc]
  have hpres : ∀ e, IsCoCartesianEdge (Q.proj ≫ c) e →
      IsCoCartesianEdge (Q.proj ≫ c) ((sectionPart q s).ι.app _ (r.app _ e)) := fun e he ↦ by
    have := (isCoCartesianEdge_iff_of_verticalHomotopy hQB R (Q.proj ≫ c) hR hRc e).1
      (by rw [hR₀]; exact he)
    rwa [← hr] at this
  have hjπ : sectionIncl q s ≫ (sectionPart q s).ι ≫ Q.proj ≫ c = p ≫ i := by
    rw [sectionIncl_ι_assoc, pushforwardIncl_proj_assoc, hqc, reassoc_of% hs]
  refine ⟨_, (sectionPart q s).ι ≫ Q.proj ≫ c, sectionIncl q s,
    isCoCartesianFibration_of_retract hQB (sectionPart q s).ι r rfl hrB hre hpres, hjπ,
    fun d ↦ sectionIncl_injective q s hs d, ?_, ?_⟩
  · intro d t a hta
    obtain ⟨x, hx⟩ := exists_sectionIncl_eq q s t ⟨a, hta.symm⟩
    refine ⟨x, (mono_iff_injective (i.app d)).1 inferInstance ?_, hx⟩
    subst hx
    exact (congrArg (fun φ : E ⟶ B ↦ φ.app d x) hjπ).symm.trans hta
  · intro K L k _ κ l₀ hl₀
    obtain ⟨l, hl, hkl, l', hl', rfl⟩ :=
      exists_lift_sectionPart hQ hre hrB k κ l₀ (by rw [hsq, hl₀])
    refine ⟨l' ≫ r, hl, hkl, fun z hz ↦ isCoCartesianEdge_of_retract _ r rfl hrB hre
      (hpres (l'.app _ z) ((isCoCartesianEdge_comp_iff_of_rlp hQ c _).2 ?_))⟩
    subst hl'
    exact hz

end InfinityCat.Straightening
