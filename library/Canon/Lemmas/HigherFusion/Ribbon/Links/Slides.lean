import Canon.Lemmas.HigherFusion.Ribbon.Links.Families
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Straighten

/-!
# Slides keep the link maps fibre bundles over the walls

The link maps of a bundle over the simplex slide to their values at the vertices.  If they are fibre
bundles over the walls, then they remain so.

## Main definitions

* `HigherFusion.Region.Operation.Constructible n`: the operations that keep this condition.
* `HigherFusion.Region.Operation.IsConstructiblyHomotopic S T`: homotopies that keep it.

## Main results

* `HigherFusion.Region.Operation.isConstructiblyHomotopic_straighten`
-/

open Set Filter Topology

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube line IsSmooth isSmooth_fst)

variable {P : ParameterSpace} {n : ℕ}

/-- Framed maps that are the identity satisfy the condition. -/
theorem IsFramedMap.isCleanOver_of_eq {R K : Region P} {U : Set P.Space} {ψ : P.Space → Fin 3 → ℝ}
    {A : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ} (hf : IsFramedMap R K U ψ A)
    (h : ∀ x ∈ U, ψ x = x.1 ∧ ∀ t, A x t = 1) (r : P.Point → P.Point → Prop) :
    IsCleanOver r R.wall U ψ A := fun x hx => by
  by_cases hw : x ∈ R.wall
  · refine ⟨fun y => y.1 2 - x.1 2, id, eventually_nhdsWithin_of_forall fun y hy => ?_,
      .inl ⟨hw, fun _ => rfl⟩⟩
    rw [(h x hx).1, (h y hy.1).1]
    rfl
  · exact hf.isClean_of_det_ne_zero {s | r s x.2} hx hw (by simp [(h x hx).2])

/-- The link maps of a last stratum are fibre bundles over the walls, over the open faces of the
simplex. -/
def TopStratum.IsConstructible {b : SimplexBundle P n} (d : TopStratum b) : Prop :=
  ∀ i : Fin (n + 1), IsCleanOver SameFace (d.fibre.pull Prod.fst).wall
    (d.U ∩ {x | x.2.2 ∈ face i (n + 1)}) (d.link i) (d.frame i)

namespace SimplexBundle

variable {b : SimplexBundle P n}

/-- The condition on a bundle with a given last stratum. -/
theorem IsConstructible.extend (hb : b.IsConstructible) {d : TopStratum b}
    (hd : d.IsConstructible) : (b.extend d).IsConstructible := fun i j h => by
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      exact ((b.extend d).isFramedMap _ _ le_rfl).isCleanOver_of_eq
        (fun x hx => (b.extend d).refl _ x hx.1) _
    | cast i =>
      simp only [SimplexBundle.extend, Fin.val_last, Fin.val_castSucc, i.2, lt_irrefl, dite_false,
        dite_true]
      exact hd i
  | cast j =>
    have hi : (i : ℕ) < n + 1 := (Fin.le_def.1 h).trans_lt j.2
    simp only [SimplexBundle.extend, Fin.val_castSucc, j.2, hi, dite_true]
    exact hb ⟨i, hi⟩ j h

/-- The condition on the last face. -/
theorem IsConstructible.init {b : SimplexBundle P (n + 1)} (hb : b.IsConstructible) :
    b.init.IsConstructible :=
  fun i j h => hb i.castSucc j.castSucc h

/-- The condition on the last stratum. -/
theorem IsConstructible.top {b : SimplexBundle P (n + 1)} (hb : b.IsConstructible) :
    b.top.IsConstructible :=
  fun i => hb i.castSucc (Fin.last _) (Fin.le_last _)

end SimplexBundle

namespace TopStratum

variable {b : SimplexBundle P n} {d : TopStratum b}

/-- The slide of the last direction keeps the condition. -/
theorem IsConstructible.slide (hd : d.IsConstructible) {κ : P.Point → ℝ}
    (hκ : IsSmooth (Q := line) κ) (h : ∀ s, κ s ∈ Icc 0 1) : (d.slide hκ h).IsConstructible :=
  fun i => (hd i).pull (θ := shrinkCube κ) (isSmooth_shrinkCube hκ)
    (fun x hx => ⟨(d.mem_slideSet κ hx.2).1 hx.1, shrinkCube_mem h hx.2⟩)
    (fun x hx y hy hr => ⟨hr.1, fun k => by
      dsimp only [shrinkCube]
      rw [hr.1]
      split_ifs
      · simp only [mul_eq_zero, hr.2 k]
      · exact hr.2 k⟩)
    (fun _ _ => Iff.rfl) (fun x hx => (d.slideLink_of_mem hx.1 hx.2).1)
    (fun x hx => congrFun (d.slideLink_of_mem hx.1 hx.2).2 0) fun _ => ⟨rfl, fun _ => Iff.rfl⟩

/-- The stratum given by a map satisfies the condition if the map does. -/
theorem isConstructible_ofMap (hb : b.IsConstructible) {D : Region P} (g : b.LastMap D)
    (hg : IsCleanOver SameFace (D.pull Prod.fst).wall g.U g.ψ g.frame) :
    (ofMap g).IsConstructible := fun i => by
  refine (hg.comp g.isFramedMap (b.isFramedMap i (Fin.last n) (Fin.le_last i))
    (hb i (Fin.last n) (Fin.le_last i))).pull (θ := Prod.map id (lower n.le_succ))
      (isSmooth_lower (P := P) n.le_succ) (fun x hx => ?_)
        (fun x _ y _ hr => ⟨hr.1, fun k => hr.2 _⟩) (fun _ _ => Iff.rfl)
          (fun x hx => mapLink_of_mem g hx.1 hx.2) (fun x hx => mapFrame_of_mem g hx.1 hx.2 0)
            fun _ => ⟨rfl, fun _ => Iff.rfl⟩
  have hx' := (mem_mapSet g hx.2).1 hx.1
  exact ⟨hx', (g.isFramedMap.mapsTo _ hx').2, lower_mem_face n.le_succ hx.2⟩

end TopStratum

namespace SimplexBundle

variable {b : SimplexBundle P n} {D : Region P}

/-- The link map of the last stratum to the one before satisfies the condition. -/
theorem _root_.HigherFusion.Region.TopStratum.IsConstructible.lastMap {d : TopStratum b}
    (hd : d.IsConstructible) : IsCleanOver SameFace (d.fibre.pull Prod.fst).wall d.lastMap.U
      d.lastMap.ψ d.lastMap.frame :=
  (hd (Fin.last n)).pull (θ := onFace) isSmooth_onFace (fun _ hx => hx)
    (fun x _ y _ hr => ⟨hr.1, fun k => by
      dsimp only [onFace]
      split_ifs
      exacts [hr.2 _, Iff.rfl]⟩) (fun _ _ => Iff.rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        fun _ => ⟨rfl, fun _ => Iff.rfl⟩

/-- The slide of a map to its value at the last vertex keeps the condition. -/
theorem isCleanOver_slideMap {g : b.LastMap D}
    (hg : IsCleanOver SameFace (D.pull Prod.fst).wall g.U g.ψ g.frame) {κ : P.Point → ℝ}
    (hκ : IsSmooth (Q := line) κ) (h₀ : ∀ s, 0 ≤ κ s) (h₁ : ∀ s, κ s ≤ 1) :
    IsCleanOver SameFace (D.pull Prod.fst).wall (slideMap g hκ h₀ h₁).U (slideMap g hκ h₀ h₁).ψ
      (slideMap g hκ h₀ h₁).frame :=
  hg.pull (θ := toVertex κ) (isSmooth_toVertex hκ n) (fun _ hx => hx.2.1)
    (fun x hx y hy hr => ⟨hr.1, fun k => by
      have key (z : ℝ) (hz : z ∈ Icc 0 1) :
          (1 - κ x.2.1) * z + κ x.2.1 = 0 ↔ κ x.2.1 = 0 ∧ z = 0 := by
        rw [add_eq_zero_iff_of_nonneg (mul_nonneg (sub_nonneg.2 (h₁ _)) hz.1) (h₀ _)]
        refine ⟨fun h => ⟨h.2, by simpa [h.2] using h.1⟩, fun h => ⟨by simp [h.2], h.1⟩⟩
      simp only [toVertex, hr.1, key _ (hx.1.1 k), key _ (hy.1.1 k), hr.2 k]⟩) (fun _ _ => Iff.rfl)
        (fun x hx => indicator_of_mem hx _) (fun x hx => congrFun (indicator_of_mem hx _) 0)
          fun _ => ⟨rfl, fun _ => Iff.rfl⟩

/-- The value of a map at the last vertex satisfies the condition. -/
theorem isCleanOver_cornerMap {g : b.LastMap D}
    (hg : IsCleanOver SameFace (D.pull Prod.fst).wall g.U g.ψ g.frame) :
    IsCleanOver Eq D.wall (cornerMap g).U (cornerMap g).ψ (cornerMap g).frame :=
  hg.pull (θ := fun s => (s, 1)) (P.contDiff_vec_retract.prodMk contDiff_const) (fun _ hx => hx)
    (fun _ _ _ _ hr => ⟨hr, fun _ => Iff.rfl⟩) (fun _ _ => Iff.rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) fun _ => rfl

/-- The map that is the same over the whole cube satisfies the condition. -/
theorem isCleanOver_constMap {K : Region P} {f : Map D K}
    (hf : IsCleanOver Eq D.wall f.U f.ψ f.frame) (h : b.fibre (Fin.last n) = K) :
    IsCleanOver SameFace (D.pull Prod.fst).wall (constMap f h).U (constMap f h).ψ
      (constMap f h).frame :=
  hf.pull (θ := Prod.fst) isSmooth_fst (fun _ hx => hx.2.1) (fun _ _ _ _ hr => hr.1)
    (fun _ _ => Iff.rfl) (fun _ hx => indicator_of_mem hx _)
      (fun _ hx => congrFun (indicator_of_mem hx _) 0) fun _ => ⟨rfl, fun _ => Iff.rfl⟩

/-- The map between the last two fibres satisfies the condition. -/
theorem IsConstructible.corner {b : SimplexBundle P (n + 1)} (hb : b.IsConstructible) :
    IsCleanOver Eq (b.fibre (Fin.last (n + 1))).wall b.corner.U b.corner.ψ b.corner.frame :=
  isCleanOver_cornerMap hb.top.lastMap

/-- Extensions by maps that satisfy the condition. -/
theorem IsConstructible.extendConst (hb : b.IsConstructible) {K : Region P} {f : Map D K}
    (hf : IsCleanOver Eq D.wall f.U f.ψ f.frame) (h : b.fibre (Fin.last n) = K) :
    (b.extendConst f h).IsConstructible :=
  hb.extend (TopStratum.isConstructible_ofMap hb _ (isCleanOver_constMap hf h))

end SimplexBundle

namespace Operation

/-- The operations that keep constructible bundles. -/
abbrev Constructible (n : ℕ) : Type 1 :=
  {T : Operation n // ∀ {P : ParameterSpace} (b : SimplexBundle P n), b.IsConstructible →
    (T.obj b).IsConstructible}

/-- Homotopies that keep constructible bundles join the two operations. -/
def IsConstructiblyHomotopic (S T : Constructible n) : Prop :=
  Relation.EqvGen (fun S T : Constructible n => ∃ H : OperationSlide S.1 T.1,
    ∀ {P : ParameterSpace} (κ : Progress P) (b : SimplexBundle P n), b.IsConstructible →
      (H.obj κ b).IsConstructible) S T

variable (n) in
/-- The identity keeps constructible bundles. -/
def Constructible.id : Constructible n := ⟨.id n, fun _ => _root_.id⟩

/-- Extensions of operations that keep constructible bundles do so. -/
def Constructible.extend (T : Constructible n) : Constructible (n + 1) :=
  ⟨T.1.extend, fun _ hb => (T.2 _ hb.init).extendConst hb.corner _⟩

/-- The operation that replaces all link maps by their values at the vertices keeps constructible
bundles. -/
theorem isConstructible_straighten {b : SimplexBundle P n} (hb : b.IsConstructible) :
    ((straighten n).obj b).IsConstructible := by
  induction n with
  | zero => exact hb
  | succ n ih => exact (ih hb.init).extendConst hb.corner _

/-- **The link maps slide to their values at the vertices through constructible bundles**, if the
bundle is constructible. -/
theorem isConstructiblyHomotopic_straighten : ∀ n, IsConstructiblyHomotopic (Constructible.id n)
    ⟨straighten n, fun _ => isConstructible_straighten⟩
  | 0 => .refl _
  | n + 1 => by
    have h : ∀ {S T : Constructible n}, IsConstructiblyHomotopic S T →
        IsConstructiblyHomotopic S.extend T.extend := fun h => by
      induction h with
      | rel S T h =>
        obtain ⟨H, hH⟩ := h
        exact .rel _ _ ⟨H.extend, fun κ b hb => (hH κ _ hb.init).extendConst hb.corner _⟩
      | refl S => exact .refl _
      | symm S T _ h => exact h.symm
      | trans S T U _ _ h h' => exact h.trans _ _ _ h'
    let F : Constructible (n + 1) := ⟨factor n, fun b hb =>
      hb.init.extend (TopStratum.isConstructible_ofMap hb.init _ hb.top.lastMap)⟩
    refine .trans _ F _ (.rel _ _ ⟨slideDirection n, fun κ b hb =>
      hb.init.extend (hb.top.slide κ.isSmooth κ.mem)⟩) (.trans _ (Constructible.id n).extend _
        (.rel _ _ ⟨slideLast n, fun κ b hb => hb.init.extend (TopStratum.isConstructible_ofMap
          hb.init _ (SimplexBundle.isCleanOver_slideMap hb.top.lastMap _ _ _))⟩)
            (h (isConstructiblyHomotopic_straighten n)))

end Operation

end HigherFusion.Region

end
